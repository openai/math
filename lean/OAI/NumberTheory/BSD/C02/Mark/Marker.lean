module

public import OAI.NumberTheory.BSD.C02.Mark.Basic

/-!
# Marking and contexts

Invariance and controlled permutations for d-prices. The testing comparison
for d-prices, including after multiplying by arbitrary other tiles.
-/

@[expose] public noncomputable section

open Filter
open OAI.NumberTheory.HeckeWeil.T (Price)
open scoped Classical

namespace OAI.NumberTheory.BSD.C02

variable {I : Type*} {K : Type} [Field K] {D : Catalog Arena2} {R S : Rack D}
  {U : Ultrafilter I} {C : Canvas I K} {p : Ink C D}

namespace Rack.Iso

section

variable {A : Type} {d : Catalog A} {r s : Rack d}

/-- Conjugation. -/
def conjugate (e : r.Iso s) : r.Aut ≃ s.Aut where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := by
    simp only [trans_assoc, trans_symm, trans_refl]
    rw [← trans_assoc, trans_symm, refl_trans]
  right_inv g := by
    simp only [trans_assoc, symm_trans, trans_refl]
    rw [← trans_assoc, symm_trans, refl_trans]

end
end Rack.Iso

namespace Tile

theorem like_mark_via (U : Ultrafilter I) (T : Tile I K R) (e : R.Iso S) (a : ℝ) :
    Like U (T.mark a) ((T.via e).mark a) := by
  have htag : (tag a (Slot.of R.Aut)).Emb (tag a (Slot.of S.Aut)) e.conjugate :=
    ⟨fun _ _ _ => imp_congr Iff.rfl e.conjugate.injective.eq_iff, fun _ => rfl⟩
  refine like_of_equiv e (fun i => e.conjugate.prodCongr (Equiv.refl (T.fmt i)))
    (fun i => htag.prodCongr (Format.emb_refl _)) ?_
  rintro i ⟨g,x⟩ r
  change T.data i x ((g : R.Aut).perm.symm r) =
    T.data i x (e.perm.symm (e.perm (g.perm.symm (e.perm.symm (e.perm r)))))
  simp

theorem Match.mark {T V : Tile I K R} (h : Match U T V) (a : ℝ) :
    Match U (T.mark a) (V.mark a) := by
  refine h.mono fun i hi => ?_
  let G := tag a (Slot.of R.Aut)
  have hm := hi.attach G (fun x e r => x ((e : R.Aut).perm.symm r)) (fun _ => rfl)
  exact ((Format.emb_comm G _).match_equiv (fun _ => rfl)).trans
    (hm.trans ((Format.emb_comm _ G).match_equiv (fun _ => rfl)))

theorem Like.mark {T : Tile I K R} {V : Tile I K S} (h : Like U T V) (a : ℝ) :
    Like U (T.mark a) (V.mark a) := by
  obtain ⟨e,h⟩ := h
  exact (like_mark_via U T e a).trans (h.mark a).like

/-- Rack permutation is readable at *both* marks, on the support. -/
def Controls (U : Ultrafilter I) (a : ℝ) (T : Tile I K R) (e : ∀ i, T.fmt i → R.Aut) :
    Prop :=
  ∀ᶠ i in U, ∀ x y, T.data i x ≠ 0 → T.data i y ≠ 0 →
    ((T.fmt i).rel 0 x y ∨ (T.fmt i).rel (wall a) x y) → e i x = e i y

variable {T : Tile I K R} {a : ℝ} {e : ∀ i, T.fmt i → R.Aut}

theorem Controls.absorb (h : Controls U a T e) :
    Match U ((T.scramble e).mark a) (T.mark a) := by
  refine h.mono fun i hi => ?_
  let Z := R.Aut × {x : T.fmt i // T.data i x ≠ 0}
  refine ⟨Z, fun z => (z.1,z.2.val), fun z => (z.1 * e i z.2,z.2), ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl⟩
  · rintro s ⟨g,x,hx⟩ ⟨f,y,hy⟩
    change ((s ∈ ({0, wall a} : Finset Arena2) → g = f) ∧ (T.fmt i).rel s x y) ↔
      ((s ∈ ({0, wall a} : Finset Arena2) → g * e i x = f * e i y) ∧ (T.fmt i).rel s x y)
    by_cases hxy : (T.fmt i).rel s x y
    · refine and_congr (imp_congr_right fun hs => ?_) Iff.rfl
      have he : e i x = e i y := hi x y hx hy (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl|rfl
        · exact Or.inl hxy
        · exact Or.inr hxy)
      rw [he, mul_left_inj]
    · simp only [hxy, and_false]
  · rintro ⟨g,x⟩ hu
    refine ⟨⟨g,x, fun hx => hu (funext fun r => congrFun hx _)⟩, rfl⟩
  · rintro ⟨g,x⟩ hu
    change R.Aut at g
    exact ⟨⟨g / e i x,x, fun hx => hu (funext fun r => congrFun hx _)⟩,
      Prod.ext (div_mul_cancel g _) rfl⟩

theorem Controls.prod_right (h : Controls U a T e) (X : Tile I K S) :
    Controls U a (T.prod X) (fun i x => (e i x.1).prod (.refl S)) := by
  refine h.mono fun i hi => ?_
  have hk (x : (T.prod X).fmt i) (hx : (T.prod X).data i x ≠ 0) :
      T.data i x.1 ≠ 0 := by
    intro hz
    refine hx (funext fun r => ?_)
    change T.data i x.1 r.1 * _ = 0
    rw [hz, Pi.zero_apply, zero_mul]
  exact fun x y hx hy hxy =>
    congrArg (·.prod (.refl S)) (hi x.1 y.1 (hk x hx) (hk y hy)
      (hxy.imp (·.1) (·.1)))

theorem tag_controls (T : Tile I K R) (U : Ultrafilter I) (a : ℝ) :
    Controls U a (T.pad (fun _ => tag a (Slot.of R.Aut))) (fun _ x => x.1) :=
  Eventually.of_forall fun _ _ _ _ _ h => h.elim (fun h => h.1 (by simp))
    (fun h => h.1 (by simp))

end Tile

namespace Canvas

variable (C) [Price.ScoreRules]

/-- Marking a tile, then probing, is itself an ordinary probe with extra legs. -/
theorem probe_mark (i : I) (a : ℝ) (G : Format Arena2)
    (L : G → (R → K) →ₗ[K] K) :
    ∃ G' L', ∀ T : Tile I K R,
      C.probe i G L (T.mark a) = C.probe i G' L' T := by
  let A := Tile.tag a (Slot.of R.Aut)
  refine ⟨G * A, fun x => (L x.1).comp (LinearMap.pi fun r =>
    LinearMap.proj ((x.2 : R.Aut).perm.symm r)), fun T => ?_⟩
  have := C.full i
  rw [probe_cost, probe_cost]
  unfold Tile.mark
  rw [Format.cost_assoc, Format.cost_comm, Format.cost_assoc]
  rfl

theorem probe_prod (i : I) (X : Tile I K S) (G : Format Arena2)
    (L : G → (↥(R * S) → K) →ₗ[K] K) :
    ∃ G' L', ∀ T : Tile I K R,
      C.probe i G L (T.prod X) = C.probe i G' L' T := by
  refine ⟨X.fmt i * G, fun x => (L x.2).comp (LinearMap.pi fun r =>
    (LinearMap.proj r.1).smulRight (X.data i x.1 r.2)), fun T => ?_⟩
  have := C.full i
  rw [probe_cost, probe_cost]
  unfold Tile.prod
  rw [Format.cost_assoc]
  rfl

end Canvas

namespace Cost

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {a b : ℝ}

theorem mixB_translate (hab : a + b = 1) (x y z : WithBot H) :
    mixB a b (x + z) (y + z) = mixB a b x y + z := by
  cases x
  · simp
  cases y
  · simp
  cases z
  · simp
  simp only [← WithBot.coe_add, mixB_coe, smul_add]
  rw [add_add_add_comm, ← add_smul, hab, one_smul]

theorem mixB_monotone [LinearOrder H] [IsOrderedAddMonoid H] [PosSMulMono ℝ H]
    (ha : 0 ≤ a) (hb : 0 ≤ b) {x y u v : WithBot H} (hx : x ≤ u) (hy : y ≤ v) :
    mixB a b x y ≤ mixB a b u v := by
  cases x
  · simp
  cases y
  · simp
  cases u
  · exact (WithBot.coe_ne_bot (le_bot_iff.mp hx)).elim
  cases v
  · exact (WithBot.coe_ne_bot (le_bot_iff.mp hy)).elim
  rw [mixB_coe, mixB_coe, WithBot.coe_le_coe]
  exact add_le_add (smul_le_smul_of_nonneg_left (WithBot.coe_le_coe.mp hx) ha)
    (smul_le_smul_of_nonneg_left (WithBot.coe_le_coe.mp hy) hb)

end Cost

namespace Ink.Sound

variable (hp : p.Sound) (a : ℝ)
include hp

theorem d_bot (T : Tile I K R) :
    p.d a T = ⊥ ↔ p.val T = ⊥ := by
  rw [d, WithBot.add_eq_bot, or_iff_left WithBot.coe_ne_bot, hp.eq_bot, hp.eq_bot]
  refine eventually_congr (Eventually.of_forall fun i => ⟨fun h => ?_, fun h => ?_⟩)
  · exact funext fun x => congrFun h ((1 : R.Aut), x)
  · exact funext fun x => funext fun _ => congrFun (congrFun h x.2) _

variable [Price.ScoreRules]

theorem d_like {T : Tile I K R} {V : Tile I K S} (h : Tile.Like C.U T V) :
    p.d a T = p.d a V := by
  rw [d, d, hp.like (h.mark a)]
  obtain ⟨e, -⟩ := h
  rw [Fintype.card_congr e.conjugate]

theorem d_control {a : ℝ} {T : Tile I K R} {e : ∀ i, T.fmt i → R.Aut}
    (h : Tile.Controls C.U a T e) :
    p.d a (T.scramble e) = p.d a T := by
  rw [d, d, hp.match_eq h.absorb]

theorem d_control_prod {a : ℝ} {T : Tile I K R} {e : ∀ i, T.fmt i → R.Aut}
    (h : Tile.Controls C.U a T e) (X : Tile I K S) :
    p.d a ((T.scramble e).prod X) = p.d a (T.prod X) :=
  hp.d_control (h.prod_right X)

theorem d_test_prod {T V W : Tile I K R} (X : Tile I K S) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c = 1) (r : I → ℝ)
    (h : ∀ᶠ i in C.U, ∀ G L, C.probe i G L T ≤
      Cost.mixB b c (C.probe i G L V) (C.probe i G L W) + ↑(r i)) :
    p.d a (T.prod X) ≤
      Cost.mixB b c (p.d a (V.prod X)) (p.d a (W.prod X)) + ↑(Cost.mk C.U r) := by
  rw [d, d, d, Cost.mixB_translate hbc, add_right_comm]
  refine add_le_add (hp.test hb hc hbc r ?_) le_rfl
  filter_upwards [h] with i hi
  intro G L
  obtain ⟨G₁,L₁,hm⟩ := C.probe_mark i a G L
  obtain ⟨G₂,L₂,hp⟩ := C.probe_prod i X G₁ L₁
  simpa only [hm, hp] using hi G₂ L₂

theorem d_prod_comm (T : Tile I K R) (X : Tile I K S) :
    p.d a (T.prod X) = p.d a (X.prod T) :=
  hp.d_like a (Tile.like_prod_comm ..)

theorem d_attach (F : I → Format Arena2) (x : ∀ i, F i → K)
    (T : Tile I K R) :
    p.d a (T.attach F x) = p.val (Tile.ordinary D F x) + p.d a T := by
  rw [d, d, ← add_assoc, hp.ordinary, ← hp.attach]
  refine congrArg (· + _) (hp.match_eq (Eventually.of_forall fun i => ?_))
  refine Format.Match.of_equiv ⟨fun x => (x.2.1,x.1,x.2.2),
    fun x => (x.2.1,x.1,x.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_ (fun _ => rfl)
  · exact fun _ _ _ => and_left_comm
  · exact fun _ => add_left_comm ..

theorem d_ordinary_prod (F : I → Format Arena2) (x : ∀ i, F i → K)
    (T : Tile I K R) :
    p.d a ((Tile.ordinary D F x).prod T) = p.val (Tile.ordinary D F x) + p.d a T := by
  rw [hp.d_like a (Tile.like_via _ _ (.leftUnit R))]
  exact hp.d_attach a F x T

variable [HeckeWeil.T.WidthRules] {a}

theorem d_norack (ha : 0 ≤ a) (T : Tile I K (1 : Rack D)) :
    p.d a T = p.val T := by
  change p.val (T.pad (fun _ => Tile.tag a (Slot.of (1 : Rack D).Aut))) + _ = _
  rw [hp.pad_tag T ha, add_assoc, ← WithBot.coe_add, ← map_add]
  rw [add_neg_cancel, map_zero, WithBot.coe_zero, add_zero]

theorem d_one (ha : 0 ≤ a) :
    p.d a (Tile.one I K D) = 0 := by
  rw [hp.d_norack ha, hp.one]

theorem d_pad_tag (ha : 0 ≤ a) (T : Tile I K R) (A : Slot) :
    p.d a (T.pad (fun _ => Tile.tag a A)) =
      p.d a T + ↑(Cost.real C.U (a * Real.log (Fintype.card A))) := by
  rw [← Tile.attach_ones, hp.d_attach, hp.ordinary]
  have h := hp.pad_tag (Tile.one I K D) ha A
  rw [hp.pad, hp.one, add_zero, zero_add] at h
  rw [h, add_comm]

theorem d_mark_prod (ha : 0 ≤ a) (T : Tile I K R) (X : Tile I K S) :
    p.d a ((T.mark a).prod X) =
      p.d a (T.prod X) + ↑(Cost.real C.U (a * Real.log (Fintype.card R.Aut))) := by
  let A := Slot.of R.Aut
  refine (hp.d_control_prod (T.tag_controls C.U a) X).trans ?_
  refine Eq.trans (hp.d_like a ?_) (hp.d_pad_tag ha _ A)
  exact Tile.Match.like (Eventually.of_forall fun _ =>
    (Format.emb_assoc ..).match_equiv (fun _ => rfl))

/-- Superadditivity of d-prices follows from the lower bound `p ≤ d`:
apply that bound on the product of the two marked tiles. Each inner marking
can be absorbed into the outer marking thanks to the control at both sites. -/
theorem d_super (ha : 0 ≤ a)
    (lower : ∀ {R : Rack D} (T : Tile I K R), p.val T ≤ p.d a T)
    (T : Tile I K R) (V : Tile I K S) :
    p.d a T + p.d a V ≤ p.d a (T.prod V) := by
  have h := lower ((T.mark a).prod (V.mark a))
  rw [hp.prod, hp.d_mark_prod ha, hp.d_prod_comm, hp.d_mark_prod ha, hp.d_prod_comm] at h
  rw [d, d, add_add_add_comm]
  refine (add_le_add h le_rfl).trans ?_
  simp only [add_assoc, ← WithBot.coe_add, ← map_add, add_neg_cancel_left, add_neg_cancel,
    map_zero, WithBot.coe_zero, add_zero, le_refl]

end Ink.Sound

/-! ## Exposure -/

namespace Format

/-- Ordinary cost of a trace at a single site (two identical zero-score slots). -/
theorem trace_atom_bound {c : HeckeWeil.T.Tariff K}
    (P : Price Arena2 c) [Price.ScoreRules] (hna : ¬ c.arch)
    (F : Format Arena2) (s : Arena2) (A : Slot) (x : (A × A) × F → K) :
    F.cost P (fun y => ∑ i : A, x ((i,i),y)) ≤
      (atom s A * atom s A * F).cost P x := by
  have := c.full_of_nonarch hna
  let M : Matrix Unit (A × A) K := Matrix.of fun _ y => if y.1 = y.2 then 1 else 0
  have he := Match.cost_eq P ((emb_oneMul F).match_equiv
    (u := fun y => ∑ i : A, x ((i,i),y)) (fun _ => rfl))
  rw [← he]
  rw [← add_zero ((atom s A * atom s A * F).cost P x), ← WithBot.coe_zero]
  refine cost_op P ((isBox_atom s A _).mul (isBox_atom s A _)) isBox_one hna (M := M) ?_ ?_ ?_
  · refine isLocal_site s fun _ i _ j _ h => congrArg (M ()) ?_
    exact Prod.ext (h.1 rfl) (h.2 rfl)
  · rintro _ ⟨i,j⟩
    simp [M, apply_ite c.scalar]
    split <;> simp
  · intro _ y
    change (∑ i : A, x ((i,i),y)) = ∑ z : A × A, M () z * x (z,y)
    simp [Fintype.sum_prod_type, M]

theorem trace_pair_bound {c : HeckeWeil.T.Tariff K}
    (P : Price Arena2 c) [Price.ScoreRules] (hna : ¬ c.arch)
    (F G : Format Arena2) (s : Arena2) (A : Slot) (x : A × F → K) (y : A × G → K) :
    (F * G).cost P (fun z => ∑ i : A, x (i,z.1) * y (i,z.2)) ≤
      (atom s A * F).cost P x + (atom s A * G).cost P y := by
  have := c.full_of_nonarch hna
  refine (trace_atom_bound P hna (F * G) s A (fun z =>
    x (z.1.1,z.2.1) * y (z.1.2,z.2.2))).trans_eq ?_
  rw [← cost_mul]
  exact Match.cost_eq P (Match.of_equiv (Equiv.prodProdProdComm A A F G)
    (fun _ _ _ => and_and_and_comm) (fun _ => add_add_add_comm ..) (fun _ => rfl))

end Format

namespace Rack

/-- Cost bound for moving all rack sites to zero or back. -/
def drag (R : Rack D) : ℝ := R.format.stride id (fun _ => (0 : Arena2))

theorem emb_drag (R : Rack D) :
    (R.format.map (fun _ => (0 : Arena2))).Emb (Format.atom 0 R.slot) (Equiv.refl R) := by
  refine ⟨fun s x y => ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro h a ha
    have hxy : x = y := h ha.symm
    rw [hxy]
  · exact fun h hs => R.format.sep (fun a => h a hs.symm)

end Rack

namespace Canvas

variable (C) [Price.ScoreRules]

def expose (T : Tile I K R) (i : I) : WithBot ℝ :=
  (Format.atom 0 R.slot * T.fmt i).cost (C.price i) (fun z => T.data i z.2 z.1)

theorem expose_map (T : Tile I K R) (i : I) :
    (R.format.map (fun _ => (0 : Arena2)) * T.fmt i).cost (C.price i)
      (fun z => T.data i z.2 z.1) = C.expose T i := by
  have := C.full i
  exact Format.Match.cost_eq _
    ((R.emb_drag.prodCongr (Format.emb_refl _)).match_equiv (fun _ => rfl))

theorem cashAt_map (T : Tile I K R) (i : I) :
    (R.format.map id * T.fmt i).cost (C.price i) (fun z => T.data i z.2 z.1) = C.cashAt T i := by
  have := C.full i
  refine Format.Match.cost_eq _
    (Format.Match.of_equiv (Equiv.prodComm R (T.fmt i)) ?_
      (fun _ => add_comm ..) (fun _ => rfl))
  intro s x y
  simp only [Format.rel_mul, Format.rel_map, id_eq, forall_eq]
  exact and_comm

theorem expose_le (T : Tile I K R) (i : I) :
    C.expose T i ≤ C.cashAt T i + ↑R.drag := by
  have := C.full i
  rw [← C.expose_map, ← C.cashAt_map, Rack.drag, Format.stride_comm]
  exact Format.cost_move_mul ..

theorem le_expose (T : Tile I K R) (i : I) :
    C.cashAt T i ≤ C.expose T i + ↑R.drag := by
  have := C.full i
  rw [← C.cashAt_map, ← C.expose_map]
  exact Format.cost_move_mul ..

theorem expose_wire_le (R : Rack D) (i : I) :
    C.expose (Tile.wire I K R) i ≤ 0 := by
  rw [expose, ← WithBot.coe_zero]
  refine Format.cost_le_pure _ ((Format.isBox_atom _ _ _).mul
    (Format.isBox_atom _ _ _)) (C.na i) ?_ ?_
  · exact Format.isLocal_atom 0 R.slot R.slot 0 0
      (Matrix.of fun y x => (Tile.wire I K R).data i x y)
  · intro x
    simp [Tile.wire, apply_ite (C.tariff i).scalar]
    split <;> simp

theorem cash_wire_le (R : Rack D) :
    (C.orig D).val (Tile.wire I K R) ≤ ↑(Cost.real C.U R.drag) := by
  rw [← Cost.mk_const, ← Cost.mkB_coe]
  exact Cost.mkB_mono (Eventually.of_forall fun i =>
    ((C.le_expose _ i).trans (add_le_add (C.expose_wire_le R i) le_rfl)).trans_eq (zero_add _))

theorem probe_le_wire (i : I) (G : Format Arena2) (L : G → (R → K) →ₗ[K] K)
    (T : Tile I K R) :
    C.probe i G L T ≤
      C.probe i G L (Tile.wire I K R) + (C.cashAt T i + ↑R.drag) := by
  rw [probe_cost, probe_cost, add_comm]
  refine le_trans ?_ (add_le_add (C.expose_le T i) le_rfl)
  have trace (y : G) (x : R → K) :
      L y x = ∑ r : R, x r * L y ((Tile.wire I K R).data i r) := by
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun s => ?_)
    simp [Finset.sum_apply, Tile.wire]
  simp_rw [show ∀ y x, L y (T.data i x) = _ from fun y x => trace y (T.data i x)]
  exact Format.trace_pair_bound _ (C.na i) _ _ _ R.slot (fun z => T.data i z.2 z.1)
    (fun z => L z.2 ((Tile.wire I K R).data i z.1))

theorem probe_wire_residual (T : Tile I K R) (h : (C.orig D).val T ≠ ⊥) :
    ∃ c : I → ℝ, (C.orig D).val T + ↑(Cost.real C.U R.drag) = ↑(Cost.mk C.U c) ∧
      ∀ᶠ i in C.U, ∀ G L,
        C.probe i G L T ≤ C.probe i G L (Tile.wire I K R) + ↑(c i) := by
  obtain ⟨r,e⟩ := Cost.mkB_exists_coe h
  refine ⟨r + fun _ => R.drag, ?_, e.mono fun i hi G L => ?_⟩
  · simp only [orig, Cost.mkB_congr e, Cost.mkB_coe, map_add, Cost.mk_const, WithBot.coe_add]
  · dsimp only at hi
    rw [Pi.add_apply, WithBot.coe_add, ← hi]
    exact C.probe_le_wire ..

end Canvas

namespace Ink.Sound

variable [Price.ScoreRules] (hp : p.Sound)
include hp

theorem le_wire (T : Tile I K R) :
    p.val T ≤ p.val (Tile.wire I K R) + ((C.orig D).val T + ↑(Cost.real C.U R.drag)) := by
  by_cases h : (C.orig D).val T = ⊥
  · rw [(hp.eq_bot T).mpr (((C.orig_sound D).eq_bot T).mp h)]
    exact bot_le
  obtain ⟨c,e,hc⟩ := C.probe_wire_residual T h
  rw [e]
  exact hp.test_le c hc

theorem fee_lower (R : Rack D) :
    Cost.real C.U (-R.drag) ≤ p.fee R := by
  have h := (hp.le_wire (Tile.wire I K R)).trans
    (add_le_add le_rfl (add_le_add (hp.dom _) le_rfl))
  rw [hp.val_wire, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe,
    le_add_iff_nonneg_right] at h
  rwa [map_neg, neg_le_iff_add_nonneg]

end Ink.Sound

theorem Canvas.orig_finite_fee [Price.ScoreRules] (C : Canvas I K) (D : Catalog Arena2) :
    (C.orig D).FiniteFee := by
  intro R
  have h := C.cash_wire_le R
  rw [(C.orig_sound D).val_wire, WithBot.coe_le_coe] at h
  exact ⟨_, Cost.eq_real_of_bdd ((C.orig_sound D).fee_lower R) h⟩

namespace Tile

omit [Field K] in
theorem Near.of_const_fmt (U : Ultrafilter I) (T : Tile I K R) (F : Format Arena2)
    (h : ∀ i, T.fmt i = F) : T.Near U := by
  obtain ⟨B,hB⟩ := (F.view.finite_supp.image norm).bddAbove
  exact ⟨B, Eventually.of_forall fun i x hx =>
    hB ⟨x, by rwa [h i] at hx, rfl⟩⟩

theorem Near.unit (U : Ultrafilter I) : (one I K D).Near U :=
  Near.of_const_fmt _ _ _ (fun _ => rfl)

theorem Near.wired (U : Ultrafilter I) : (wire I K R).Near U :=
  Near.of_const_fmt _ _ _ (fun _ => rfl)

theorem Near.prod {T : Tile I K R} {V : Tile I K S} (h : T.Near U) (k : V.Near U) :
    (T.prod V).Near U := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  refine ⟨max a b, ?_⟩
  simp only [Tile.prod, Format.supp_mul]
  filter_upwards [h,k] with i h k x hx
  rcases hx with hx|hx
  · exact le_max_of_le_left (h x hx)
  · exact le_max_of_le_right (k x hx)

theorem Near.pi {J : Type} [Fintype J] [DecidableEq J] {r : J → Rack D}
    {T : ∀ j, Tile I K (r j)} (h : ∀ j, (T j).Near U) : (pi T).Near U := by
  choose a ha using h
  obtain ⟨B,hB⟩ := (Set.finite_range a).bddAbove
  refine ⟨B, ?_⟩
  simp only [Tile.pi, Format.supp_pi]
  filter_upwards [eventually_all.mpr ha] with i hi x hx
  obtain ⟨j,hx⟩ := Set.mem_iUnion.mp hx
  exact (hi j x hx).trans (hB ⟨j,rfl⟩)

end Tile

end OAI.NumberTheory.BSD.C02
