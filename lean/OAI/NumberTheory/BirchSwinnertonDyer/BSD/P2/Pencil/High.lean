module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Signals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Mirror.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil} {F : Level}

open Finset Real Primary

variable {S : Finset P.Point}

namespace Mirror
variable (m : P.Mirror F S)

lemma far_upper (good : ∀ᶠ v in outside, P.Sound v)
    (x : P.Point) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in m.far, (P.crop a.E a.y x).width ≤ (1+ε)*P.ht a.y := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((P.supplyCost + 1 : ℝ) / ε)
  have np : (0:ℝ) < n := lt_trans (by positivity) hn
  obtain ⟨i,s,hi,hs,ne,h⟩ := P.supply (Finsupp.single x n)
  obtain ⟨C,_,hc⟩ := P.nVal_bdd hs
  filter_upwards [m.far_E (exclude (good.and (outside.primitive hs ne))),
    m.far_point (hs.freq ne), m.far_height (fun E ↦ log C * (wall E).width)]
    with a ha hy hh
  have le : (n : ℝ) • P.crop a.E a.y x + P.nLog a.y i s ≤ log C • wall a.E := by
    rintro (v|z)
    · rw [Pole.add_apply,Pole.smul_apply,Pole.smul_apply,crop_inl,wall_inl]
      split
      · rw [mul_zero,zero_add,mul_one,P.nLog_inl v _ _ hy]
        exact log_le_log (v.abs.pos (mt (P.nVal_eq_zero ..).mp hy)) (hc _ _)
      obtain ⟨snd,ps⟩ := ha v ‹_›
      rw [mul_zero,snd.log_value ps hy, ← sub_eq_add_neg,sub_nonpos]
      have hnx : n ≤ s.zeros x := Finsupp.single_le_iff.mp h
      have hx : x ∈ s.zeros.support :=
        Finsupp.mem_support_iff.mpr (((show 0 < n by exact_mod_cast np).trans_le hnx).ne')
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hnx : (n:ℝ) ≤ s.zeros x)
        (P.contact_nonneg ..)).trans (single_le_sum (fun z _ ↦
          mul_nonneg (Nat.cast_nonneg (s.zeros z)) (P.contact_nonneg v z a.y)) hx)
    · simp [crop_pin _ _ _ z,P.nLog_pin _ _ _ z,wall_pin _ z]
  have up := Pole.width_le_width le
  rw [Pole.width_add,Pole.width_smul,P.nLog_width,Pole.width_smul] at up
  have coef : 1 + (i:ℝ)*P.deg ≤ n * (1+ε) := by
    rw [Finsupp.sum_single_index rfl] at hi
    have : (i:ℝ)*P.deg ≤ n + P.supplyCost := by exact_mod_cast hi
    linarith only [this,(div_lt_iff₀ he).mp hn]
  apply le_of_mul_le_mul_left _ np
  linarith only [up,hh,mul_le_mul_of_nonneg_right coef (P.ht_nonneg' a.y)]



def roots (u) := (m.form u).zeros.support

lemma mem_roots (u y) : y ∈ m.roots u ↔ P.uVal y (m.form u) = 0 := by
  rw [roots,(m.at_form _).mem_zeros (m.ne _),P.order_ne_zero_iff]

variable (full : P.IsFull) (hf : P.AtLevel F) {g : GQ}

include full hf

lemma swing_root (hg : F.res g = 1) {u y} (hy : y ∈ m.roots u) :
    P.swing g y ∈ m.roots (g u) := by
  rw [mem_roots,form,map_sub,map_smul,smul_eq_mul] at hy ⊢
  have a := full.moves hf hg y
  rw [a.val hg m.sF, a.val hg (m.tF hf), ← map_mul, ← map_sub,hy,map_zero]

lemma swing_simple (hg : F.res g = 1) {u} (h : P.Simple P.very (m.form u)) :
    P.Simple P.very (m.form (g u)) := by
  refine (m.at_form _).simple (m.ne _) (h.card.ge.trans ?_)
  exact card_le_card_of_injOn (P.swing g) (fun _ hy ↦ m.swing_root full hf hg hy)
    (full.swing_inj hf hg).injOn

omit full hf in
private lemma fixed (hg : F.res g = 1) {a : Qbar} (ha : a ∈ F.toIntermediateField) :
    g a = a := (F.coe_res g ⟨_,ha⟩).symm.trans (by rw [hg];rfl)



lemma can_shift : ∃ k ∈ F.toIntermediateField, m.ShiftOK k := by
  have good (x) :
      ∀ᶠ n : ℕ in cofinite, ∀ g : GQ, F.res g ≠ 1 →
        P.Simple P.very (m.form (g (m.z x - n*F.spark) + n*F.spark)) := by
    have seed (c d : Qbar) (ne : d ≠ F.spark) :
        ∀ᶠ n : ℕ in cofinite, P.Simple P.very (m.form (c + n*(F.spark-d))) := by
      have inj : Function.Injective (fun n : ℕ ↦ c + n*(F.spark-d)) :=
        fun _ _ h ↦ Nat.cast_injective
          (mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (add_left_cancel h))
      exact inj.tendsto_cofinite.eventually (m.simple full)
    let conj (c : Qbar) := Set.range (fun g : GQ ↦ g c)
    have all : ∀ᶠ n : ℕ in cofinite, ∀ c ∈ conj (m.z x), ∀ d ∈ conj F.spark \ {F.spark},
        P.Simple P.very (m.form (c + n*(F.spark-d))) := by
      refine (finite_conjugates _).eventually_all.mpr fun c _ ↦
        ((finite_conjugates _).sdiff).eventually_all.mpr fun d hd ↦ seed c d hd.2
    filter_upwards [all] with n hn g ne
    have ng : g F.spark ≠ F.spark := by
      intro e
      exact ne ((F.spark_res g 1 e).trans (map_one _))
    rw [map_sub,map_mul,map_natCast, sub_add, ← mul_sub]
    convert hn _ ⟨g,rfl⟩ _ ⟨⟨g,rfl⟩,ng⟩ using 3
    ring
  obtain ⟨n,hn⟩ := (S.finite_toSet.eventually_all.mpr (fun x _ ↦ good x)).exists
  have km : (n:Qbar)*F.spark ∈ F.toIntermediateField :=
    mul_mem (natCast_mem ..) F.spark_mem
  refine ⟨_,km,fun x hx g ↦ ?_⟩
  by_cases hg : F.res g = 1
  · rw [map_sub,fixed hg km,sub_add_cancel]
    exact m.swing_simple full hf hg (m.simple_z hx)
  exact hn x hx g hg


lemma swing_root_same (hg : F.res g = 1) {u y} (hy : y ∈ m.roots u)
    (hu : u ∈ F.toIntermediateField) : P.swing g y ∈ m.roots u := by
  simpa only [fixed hg hu] using m.swing_root full hf hg hy

lemma root_degree {u y} (hy : y ∈ m.roots u) (hu : u ∈ F.toIntermediateField) :
    (P.stamp y).degree ≤ F.degree * (P.very * P.deg) :=
  (degree_stamp (m.roots u) (fun _ hg ↦
    ⟨_,m.swing_root_same full hf hg hy hu,full.moves hf hg y⟩)).trans
    (Nat.mul_le_mul_left _ ((m.at_form _).zeros_card_le (m.ne u)))

lemma root_unram {u y} (hy : y ∈ m.roots u) (hu : u ∈ F.toIntermediateField)
    {L : Level} {p : Nat.Primes} (lu : L.Unram p) (hf' : F.Unram p)
    (hs : ∀ v : AbsPlace, v.base = .finite (ratPlace p) → P.Spread v P.very (m.form u)) :
    ((P.stamp y).hull L).Unram p := by
  intro g hg
  have e := hf'.res_eq_one hg
  refine (P.stamp y).fix_hull L g (lu.res_eq_one hg) (fun b ↦ ?_)
  have eb : F.res (b⁻¹*g*b) = 1 := by simp [e]
  have n := full.moves hf eb y
  obtain ⟨v,hv,h⟩ := n.near_inertia full hg b
  have a := (hs v hv).uniq hy (m.swing_root_same full hf eb hy hu) h
  rw [← a] at n
  exact n.fix_stamp

end Mirror


/-- Most of the height of y is also contact against x, over
selected primes. -/
private def Flare (P : Pencil) (E : Level) (U : Set Nat.Primes) (ε : ℝ) (x y : P.Point) :=
  ∃ d : Pole, d.AtLevel E ∧ d.IsPin ∧ |d.width - P.ht y| ≤ ε * P.ht y ∧
    ∀ v : AbsPlace, d (.inl v) ≠ 0 →
      d (.inl v) = P.contact v x y ∧
      (∀ w : AbsPlace, w.base = v.base → P.Sound w) ∧
      ∃ p ∈ U, v.base = .finite (ratPlace p) ∧ E.Unram p

/-! ## Extracting the signals of a flare at its own level -/

structure Signal (P : Pencil) (x y : P.Point) {E : Level} (w : FPlace E) (j : ℕ) : Prop where
  all (v : AbsPlace) (hv : v.base = .finite (ratPlace w.p)) : P.Sound v
  contact (v : AbsPlace) (hv : v.res E = .finite w) : P.contact v x y = j * logPeriod w.p

variable {E : Level} {x y : P.Point} {w : FPlace E} {j : ℕ}

lemma origin_of_res {v : AbsPlace} (hv : v.res E = .finite w) :
    v.base = .finite (ratPlace w.p) := by
  have e : v.base = (v.res E).below ℚ := by simp
  rw [e,hv,Place.below_finite,w.below_rat]

lemma Signal.turn (h : P.Signal x y w j) (f : P.IsFull)
    {g : GQ} {x' y'} (mx : P.Moves g x x') (my : P.Moves g y y') :
    P.Signal x' y' (E.res g • w) j := by
  constructor
  · rw [FPlace.p_smul]
    exact h.all
  · intro v hv
    let u := g⁻¹ • v
    change v.res E = (E.res g) • Place.finite w at hv
    have e : u.res E = .finite w := by simp [u,hv]
    rw [FPlace.p_smul, show v = g • u from (smul_inv_smul g v).symm,
      mx.contact my f (h.all _ (origin_of_res e)).metric.nonarch, h.contact u e]



structure Broadcast (P : Pencil) (x y : P.Point) (U : Set Nat.Primes)
    (ε : ℝ) (F : Level) where
  T : Finset (FPlace F)
  j : FPlace F → ℕ
  total : |(∑ v ∈ T, F.mass (.finite v) * (j v * logPeriod v.p)) - P.ht y| ≤ ε * P.ht y
  info (v) (hv : v ∈ T) :
    0 < j v ∧ v.p ∈ U ∧ F.Unram v.p ∧ P.Signal x y v (j v)

private lemma as_rat {u : Place F} {p : Nat.Primes}
    (h : u.below ℚ = .finite (ratPlace p)) : ∃ v, u = .finite v ∧ v.p = p := by
  cases u with
  | finite v =>
      rw [Place.below_finite,v.below_rat] at h
      exact ⟨v,rfl,Place.finite.inj h⟩
  | infinite w => rw [Place.below_infinite] at h; cases h

private lemma Flare.broadcast {ε} {U} (h : P.Flare F U ε x y) (f : P.IsFull)
    (hx : P.Based x F) (hy : P.Based y F) :
    Nonempty (P.Broadcast x y U ε F) := by
  obtain ⟨d,t,pin,width,a⟩ := h
  let T := (d.downFinsupp F).support.preimage Place.finite
    (fun _ _ _ _ eq ↦ Place.finite.inj eq)
  have mem (v) : v ∈ T ↔ d.down F (.finite v) ≠ 0 := by simp [T]
  have info (v) (hv : v ∈ T) : ∃ j : ℕ, d.down F (.finite v) = j * logPeriod v.p ∧
      0 < j ∧ v.p ∈ U ∧ F.Unram v.p ∧ P.Signal x y v j := by
    obtain ⟨b,r⟩ := AbsPlace.surjective_res F (.finite v)
    have db : d.down F (.finite v) = d (.inl b) := by rw [← r,t.down_res]
    obtain ⟨c,s,p,u,e₀,n⟩ := a b (db ▸ (mem v).mp hv)
    have : v.p = p := Place.finite.inj ((origin_of_res r).symm.trans e₀)
    subst p
    obtain ⟨k,pos,ck⟩ := f.contact_multiple hx hy (s b rfl).metric.nonarch
      (by rw [← c, ← db]; exact (mem v).mp hv) r n
    refine ⟨k,by rw [db,c,ck],pos,u,n,?_,?_⟩
    · rw [← e₀]; exact s
    · intro z hz
      have eq : P.contact z x y = P.contact b x y :=
        (hx.depth hy).place (hz.trans r.symm)
      rw [eq,ck]
  choose! k eq ok using info
  refine ⟨⟨T,k,?_,ok⟩⟩
  have sum : ∑ v ∈ T, F.mass (.finite v) * (k v * logPeriod v.p) = d.width := by
    have rhs := t.width_pin
    rw [pin.pin_eq] at rhs
    rw [rhs,finsum_eq_sum_of_support_subset (s := (d.downFinsupp F).support)]
    · apply sum_bij (fun v _ ↦ Place.finite v)
      · intro _ hv; exact mem_preimage.mp hv
      · exact fun _ _ _ _ ↦ Place.finite.inj
      · intro u hu
        obtain ⟨b,rfl⟩ := AbsPlace.surjective_res F u
        have hn : d (.inl b) ≠ 0 := by simpa [t.down_res] using hu
        obtain ⟨_,_,p,_,e,_⟩ := a b hn
        obtain ⟨v,hv,_⟩ := as_rat (u := b.res F) (by simpa using e)
        exact ⟨v,mem_preimage.mpr (hv ▸ hu),hv.symm⟩
      · intro v hv
        rw [eq v hv,mul_comm]
    · intro v hv
      simp only [mem_coe,Finsupp.mem_support_iff,d.downFinsupp_apply]
      exact left_ne_zero_of_mul hv
  rwa [sum]

/-! ## Simultaneous contact -/

/-- One arbitrarily high point of bounded absolute degree (of the
field of coordinates), with simultaneous contact estimates. The
contacts are on the level obtained by adjoining the new point
and its conjugates. -/
def HighSupply (P : Pencil) (D : ℕ) : Prop :=
  ∀ (L : Level) (S : Finset P.Point), (∀ x ∈ S, P.Based x L) →
    ∀ U ∈ (cofinite : Filter Nat.Primes), ∀ ε : ℝ, 0 < ε → ∀ H : ℝ,
    ∃ y : P.Point, H ≤ P.ht y ∧ (P.stamp y).degree ≤ D ∧
      ∀ x ∈ S, Nonempty (P.Broadcast x y U ε ((P.stamp y).hull L))


private lemma ban {r : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, r p) :
    ∀ᶠ E : Ban in atTop, ∀ v : Place ℚ, v ∉ E →
      ∃ p, v = .finite (ratPlace p) ∧ r p := by
  have t := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop (insert (.infinite ratInf)
    (t.toFinset.image (fun p ↦ Place.finite (ratPlace p))))] with E he v hv
  cases v with
  | finite p =>
      refine ⟨p,rfl, by_contra fun n ↦ hv (he ?_)⟩
      exact mem_insert_of_mem (mem_image_of_mem _ (t.mem_toFinset.mpr n))
  | infinite _ =>
      exact False.elim (hv (he (mem_insert_self ..)))

lemma IsFull.high_supply [P.IsArith] (h : P.IsFull) : ∃ D, P.HighSupply D := by
  obtain ⟨F,f⟩ := P.eventually_atLevel.exists
  let d := F.degree * (P.very * P.deg)
  refine ⟨d,fun L S hS U hU ε he H ↦ ?_⟩
  obtain ⟨m⟩ := h.mirror F S
  obtain ⟨k,hk,hs⟩ := m.can_shift h f
  have hu : ∀ᶠ p in cofinite, p ∈ U ∧ F.Unram p ∧ L.Unram p :=
    (eventually_mem_set.mpr hU).and (F.eventually_unram.and L.eventually_unram)
  obtain ⟨a,rat,zero,high,avoid,sp,w⟩ := m.far_exists k <|
    m.far_val.and <|
    (m.far_height (fun _ ↦ H)).and <| (m.far_E (ban hu)).and <|
    (m.far_spread h.sound hs).and <|
    S.finite_toSet.eventually_all.mpr (fun x hx ↦
      (m.far_width h.sound hx he).and (m.far_upper h.sound x he))
  have ground : a.u ∈ F.toIntermediateField := by
    obtain ⟨q,e⟩ := rat
    rw [e]
    exact add_mem (F.toIntermediateField.algebraMap_mem _) hk
  have hy := (m.mem_roots ..).mpr zero
  have deg : (P.stamp a.y).degree ≤ d := m.root_degree h f hy ground
  let E := (P.stamp a.y).hull L
  have le : L ≤ E := Sticker.le_hull ..
  have be := P.based_stamp a.y L
  refine ⟨a.y,high,deg,fun x hx ↦ ?_⟩
  refine Flare.broadcast ?_ h ((hS x hx).mono le) be
  refine ⟨P.crop a.E a.y x,?_,crop_pin _ _ _,?_,?_⟩
  · have dm := ((hS x hx).mono le).depth be
    have wall_level : (wall a.E).AtLevel E := Pole.AtLevel.sum fun _ _ ↦ Pole.atLevel_atBase ..
    exact dm.sub (wall_level.mul dm)
  · rw [abs_le]
    constructor <;> linarith only [(w x hx).1,(w x hx).2]
  intro v hn
  have out : v.base ∉ a.E := fun e ↦ hn (by rw [crop_inl,_root_.ite_eq_left e])
  obtain ⟨p,base,pu,fu,lu⟩ := avoid v.base out
  have hs' (w) (e : w.base = v.base) := sp x hx v w rat hn e.symm
  refine ⟨by rw [crop_inl,_root_.ite_eq_right out],fun w e ↦ (hs' w e).1,p,pu,base,?_⟩
  exact m.root_unram h f hy ground lu fu (fun w e ↦ (hs' w (e.trans base.symm)).2)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
