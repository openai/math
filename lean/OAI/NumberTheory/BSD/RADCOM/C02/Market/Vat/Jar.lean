module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Casting
public import OAI.NumberTheory.RankCircuits.Aero.Peak

/-!
# Extended boxes

Adapted from RC Aero.Case and Peak. A jar specifies the mesh,
replication, temperature and rendering choices. The jar's menu
includes a take-or-skip option for each show. Its peak is the
maximum cost per replica.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open scoped Pointwise

variable {K L α β : Type} [Field K] [Field L] {D : Deck}

variable (K D) in
structure Jar (P : Market D.S.Site L) where
  σ : K →+* L
  M : Mesh
  n : ℕ
  t : ℕ+
  cast : Casting K D P

namespace Jar

variable {P : Market D.S.Site L} (j : Jar K D P)

def menu : XCfg D.S K α →+ Set (Ledger P (Fin j.n → α)) where
  toFun x :=
    boxes P j.σ j.M j.n j.t x.base +
    (x.tokens.map fun z =>
      {0, repeatBy (Fin j.n) (j.cast.token z.script z.read z.center z.size)}).sum
  map_zero' := by simp
  map_add' := by intros; simp; exact add_add_add_comm ..

lemma legacy (x : XCfg D.S K α) (h : x.tokens = 0) :
    j.menu x = boxes P j.σ j.M j.n j.t x.base := by simp [menu,h]

@[simp] lemma menu_sensor (z : Sensor K α) :
    j.menu (sensor z) = Set.range (packet P j.σ j.M j.t z) := by simp [menu]

@[simp] lemma menu_play (q : XCfg.Script K) (f : α → q.A) (c s) :
    j.menu (play q f c s) = {0, repeatBy (Fin j.n) (j.cast.token q f c s)} := by simp [menu]

/-- Regularity: positive replication, finite-above boxes. -/
structure Good : Prop where
  pos : 0 < j.n
  finite {α : Type} [Finite α] [Nonempty α] (x : XCfg D.S K α) : ∀ u ∈ j.menu x, cost u ≠ ⊤

variable [Finite α]

def peak (x : XCfg D.S K α) : ℝ :=
  (⨆ u ∈ j.menu x, cost u).toReal / j.n

lemma legacy_peak (x : XCfg D.S K α) (h : x.tokens = 0) :
    j.peak x = Aero.peak P j.σ j.M j.n j.t x.base := by rw [peak, legacy j x h]; rfl

variable [Nonempty α] {x : XCfg D.S K α}

@[simp] lemma menu_record (p : D.S.Site) (f : α → β) :
    j.menu (record p f) = {repeatBy (Fin j.n) (stamp P p f)} := by simp [menu]

lemma menu_finite (x : XCfg D.S K α) :
    (j.menu x).Finite := by
  induction x using XCfg.induction_on
  case add h g => rw [map_add]; exact h.add g
  case zero => rw [map_zero]; exact Set.finite_singleton _
  case mask => rw [menu_sensor]; exact Set.finite_range _
  case play => rw [menu_play]; exact (Set.finite_singleton _).insert _
  case record => rw [menu_record]; exact Set.finite_singleton _

lemma baseline (x : XCfg D.S K α) :
    repeatBy (Fin j.n) (notes P x.base) ∈ j.menu x := by
  induction x using XCfg.induction_on
  case add h g =>
    rw [map_add, base_add, map_add,map_add]
    exact Set.add_mem_add h g
  case mask => rw [legacy _ _ (by simp)]; exact base_mem_boxes _
  all_goals simp

variable {j}

variable {B : Type} {f : α → B} {p q : D.S.Site}

lemma box_hand {u} (hu : u ∈ j.menu x) (h : x.Holds p f) :
    Hand u (repeatBy (Fin j.n) (stamp P p f)) := by
  obtain ⟨_,he,_,_,rfl⟩ := hu
  exact (Aero.box_hand he h).more

section
variable [Finite β] [Nonempty β]

variable (j)

lemma menu_pull (x : XCfg D.S K α) {g : β → α} (hg : Function.Surjective g) :
    j.menu (pull g x) = pre (fun a => g ∘ a) '' j.menu x := by
  induction x using XCfg.induction_on
  case zero => simp; rfl
  case add h g => rw [map_add,map_add,map_add,h,g,Set.image_add]
  case record => simp [pre_repeatBy]
  case play =>
    simp [pre_repeatBy, Casting.pre_token, Set.image_insert_eq]
  case mask =>
    rw [pull_mask,menu_sensor,menu_sensor,← Set.range_comp]
    congr 1
    funext o
    simp [packet,debit,Mesh.step,Mesh.span,Set.range_comp,hg.range_eq]
    rw [wave,wave,pre_post]
    rfl

lemma peak_pull (x : XCfg D.S K α) (e : β ≃ α) :
    j.peak (pull e x) = j.peak x := by
  have hh (u : Ledger P (Fin j.n → α)) : cost (pre (fun a => e ∘ a) u) = cost u :=
    cost_equiv u (Equiv.arrowCongr (.refl _) e)
  rw [peak,peak, menu_pull j x e.surjective]
  simp_rw [iSup_image,hh]

end

namespace Good

lemma peak_max (hn : j.Good) (hx : x.Sep) :
    IsGreatest (cost '' j.menu x) (((j.n:ℝ) * j.peak x : ℝ) : EReal) := by
  obtain ⟨u,hu,high⟩ := Set.exists_max_image (j.menu x) cost (j.menu_finite _)
    ⟨_,j.baseline x⟩
  have hlo : 0 ≤ cost u := by
    refine le_trans ?_ (high _ (j.baseline x))
    rw [cost_repeatBy]
    exact nsmul_nonneg (cost_notes (show x.base.Sep from hx)) _
  have hhi : cost u ≠ ⊤ := by
    exact hn.finite _ _ hu
  rw [peak, mul_div_cancel₀ _ (by have := hn.pos; positivity),
    show (⨆ u ∈ j.menu x, cost u) = cost u from
      le_antisymm (iSup₂_le high) (le_iSup₂_of_le u hu le_rfl), EReal.coe_toReal hhi
        (ne_of_gt (lt_of_lt_of_le (by simp) hlo))]
  exact ⟨⟨_,hu,rfl⟩, by rintro _ ⟨_,hv,rfl⟩; exact high _ hv⟩

lemma peak_witness (hn : j.Good) (hx : x.Sep) :
    ∃ u ∈ j.menu x, cost u = ↑((j.n:ℝ) * j.peak x) :=
  (peak_max hn hx).1

lemma le_peak (hn : j.Good) (hx : x.Sep) {u} (hu : u ∈ j.menu x) :
    cost u ≤ ↑((j.n:ℝ) * j.peak x) :=
  (peak_max hn hx).2 ⟨_,hu,rfl⟩

lemma peak_le (hn : j.Good) (hx : x.Sep) {c : ℝ}
    (h : ∀ u ∈ j.menu x, cost u ≤ ↑((j.n:ℝ)*c)) :
    j.peak x ≤ c := by
  obtain ⟨u,hu,e⟩ := peak_witness hn hx
  exact le_of_mul_le_mul_left
    (EReal.coe_le_coe_iff.mp (e.ge.trans (h _ hu))) (by have := hn.pos; positivity)

lemma peak_nn (hn : j.Good) (hx : x.Sep) : 0 ≤ j.peak x := by
  have h := le_peak hn hx (j.baseline x)
  rw [cost_repeatBy] at h
  exact nonneg_of_mul_nonneg_right
    (EReal.coe_le_coe_iff.mp ((nsmul_nonneg (cost_notes (show x.base.Sep from hx)) _).trans h))
    (by have := hn.pos; positivity)

lemma peak_mono (hn : j.Good) (hx : x.Sep) (y : XCfg D.S K α) :
    j.peak x ≤ j.peak (x+y) := by
  apply peak_le hn hx

  intro u hu
  exact (cost_mono (le_add_of_nonneg_right (repeatBy_nn (stock_notes y.base).pos))).trans
    (le_peak hn hx.add (by rw [map_add]; exact Set.add_mem_add hu (j.baseline y)))

lemma peak_free (hn : j.Good) (hx : x.Sep) (h : x.Holds p f) :
    j.peak (x + record p f) = j.peak x := by
  refine le_antisymm (peak_le hn hx.add ?_) (peak_mono hn hx _)
  rw [map_add,menu_record]
  rintro _ ⟨_,hu,_,he,rfl⟩
  dsimp only
  rw [Set.mem_singleton_iff.mp he,(box_hand hu h).eq]
  exact le_peak hn hx hu

lemma peak_move (hn : j.Good) (hx : (x + record p f).Sep) :
    j.peak (x + record q f) ≤ j.peak (x + record p f) +
      P.q.dist p q * Config.rangeLog f := by
  apply peak_le hn (by simpa [sep_iff] using hx)
  rw [map_add,menu_record,mul_add,EReal.coe_add]

  rintro _ ⟨_,hu,_,he,rfl⟩
  rw [Set.mem_singleton_iff.mp he]
  refine (cost_mono (add_le_add le_rfl (repeatBy_le (stamp_move p q f)))).trans ?_
  rw [map_add (repeatBy _),repeatBy_coin,Fintype.card_fin,← add_assoc,cost_coin]
  exact add_le_add (le_peak hn hx (by rw [map_add,menu_record]; exact Set.add_mem_add hu rfl)) le_rfl

variable [Finite β] [Nonempty β]

lemma peak_prod (hn : j.Good) {y : XCfg D.S K β} (hx : x.Valid) (hy : y.Valid) :
    j.peak (x.prod y) = j.peak x + j.peak y := by
  have ee := (hx.prod hy).sep
  have he (u : Ledger P (Fin j.n → α)) (v : Ledger P (Fin j.n → β)) :
      cost (pre (fun a => Prod.fst ∘ a) u + pre (fun a => Prod.snd ∘ a) v) =
        cost u + cost v := by
    rw [← cost_prod, ← cost_equiv (pre _ u + pre _ v) (Equiv.arrowProdEquivProdArrow ..),
        map_add (pre _), pre_pre, pre_pre]
    rfl
  apply le_antisymm
  · apply peak_le hn ee
    rw [XCfg.prod,map_add,menu_pull j x Prod.fst_surjective,menu_pull j y Prod.snd_surjective,
        mul_add,EReal.coe_add]
    rintro _ ⟨_,⟨_,hu,rfl⟩,_,⟨_,hv,rfl⟩,rfl⟩
    exact (he _ _).le.trans (add_le_add (le_peak hn hx.sep hu) (le_peak hn hy.sep hv))
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < j.n by have := hn.pos; positivity)
    obtain ⟨u,hu,eu⟩ := peak_witness hn hx.sep
    obtain ⟨v,hv,ev⟩ := peak_witness hn hy.sep
    rw [mul_add, ← EReal.coe_le_coe_iff, EReal.coe_add, ←eu,←ev,←he]
    refine le_peak hn ee ?_
    rw [XCfg.prod,map_add,menu_pull j x Prod.fst_surjective,menu_pull j y Prod.snd_surjective]
    exact Set.add_mem_add ⟨_,hu,rfl⟩ ⟨_,hv,rfl⟩

end Good

end Jar

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
