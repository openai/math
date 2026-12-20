module

public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Spec
public import OAI.NumberTheory.BSD.C03.ExtD.Opt.Spec
import OAI.NumberTheory.BSD.C03.ExtD.Opt.Condition
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Cyl.AmbientBasic
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Tail
import OAI.NumberTheory.BSD.Cat.Cyl.Disc
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Basic
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Old

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C03.ExtD

open ShaFiniteness Stage Obj
open scoped ShaFiniteness.AddSeed

theorem factor_eq {C : Stage} {X Y Z : C.Obj}
    (g : X ⟶ₒ Z) (p : Z ⟶ₒ X) (q : Z ⟶ₒ Y) (r : Y ⟶ₒ Z)
    (hg : p.comp g = X.id) (hq : q.comp r = Y.id)
    (U : X.Cut) :
    (q.comp g).map U = r.comap (q.ker ⊔ (g.range ⊓ p.comap U)) := by
  rw [Hom.comp_map, ← g.map_comap, ← p.comp_comap, hg, Hom.id_comap,
      ← q.comap_map, ← q.comp_comap, hq, Hom.id_comap]

/-- Image along a generic old map is expressible with old constants, lattice
operations and seed preimages, using a graph in a seed product. -/
theorem retained_map_old
    {S : AddSeed} {C D : Stage} (M : S.Model C) (F : Stage.AddFun C D) [F.Exact]
    (P : ∀ x, (F.obj (M.obj x)).Cut → Prop)
    (old : ∀ {x} U, P x (F.cut U))
    (inf : ∀ {x U V}, P x U → P x V → P x (U ⊓ V))
    (sup : ∀ {x U V}, P x U → P x V → P x (U ⊔ V))
    (co : ∀ {x y} (f : x ⟶ₚ y) {U}, P y U → P x ((F.map (M.map f)).comap U))
    {x y : S.Obj} (f : M.obj x ⟶ₒ M.obj y) {U} (hU : P x U) :
    P y ((F.map f).map U) := by
  let p := M.map (S.fst x y)
  let q := M.map (S.snd x y)
  let r := M.map (S.inr x y)
  let g := M.map (S.inl x y) + r.comp f
  have pg : (F.map p).comp (F.map g) = (F.obj (M.obj x)).id := by
    rw [← F.map_comp]
    dsimp only [p, g, r]
    rw [Hom.comp_add, ← Hom.assoc, ← M.map_comp, ← M.map_comp,
        S.fst_inl, S.fst_inr, M.map_zero, Hom.zero_comp, add_zero, M.map_id, F.map_id]
  have qg : (F.map q).comp (F.map g) = F.map f := by
    rw [← F.map_comp]
    dsimp only [q, g, r]
    rw [Hom.comp_add, ← Hom.assoc, ← M.map_comp, ← M.map_comp,
        S.snd_inl, S.snd_inr, M.map_zero, zero_add, M.map_id, Hom.id_comp]
  have qr : (F.map q).comp (F.map r) = (F.obj (M.obj y)).id := by
    dsimp only [q, r]
    rw [← F.map_comp, ← M.map_comp, S.snd_inr, M.map_id, F.map_id]
  rw [← qg, factor_eq _ _ _ _ pg qr U, ← F.cut_ker, ← F.cut_range]
  exact co (S.inr x y) (sup (old _) (inf (old _) (co (S.fst x y) hU)))


open HeckeWeil.AR

/-- A closed sublattice giving full call values retains weak prefixes.
Restrict by declaring cuts outside it nonregular. -/
theorem retained_weak {L : Type 1} [RankLat L] (D : Degree L)
    (hd : D.Closed) (S : Set L) (hc : IsClosed S) (hb : ⊥ ∈ S) (ht : ⊤ ∈ S)
    (hi : ∀ {U V}, U ∈ S → V ∈ S → U ⊓ V ∈ S)
    (hs : ∀ {U V}, U ∈ S → V ∈ S → U ⊔ V ∈ S)
    (full : ∀ t a, (∀ U, D.reg U → U ∈ S → D.d U - t * len U ≤ a) → D.call t ≤ a)
    (s : ℝ) : D.weak s ∈ S := by
  obtain ⟨M, hM⟩ := D.bdd
  let E := Degree.of (fun U => D.reg U ∧ U ∈ S) D.d
    ⟨D.reg_bot, hb⟩ ⟨D.reg_top, ht⟩
    (fun u v => ⟨D.reg_inf u.1 v.1, hi u.2 v.2⟩)
    (fun u v => ⟨D.reg_sup u.1 v.1, hs u.2 v.2⟩)
    D.d_bot (fun u v => D.supermod u.1 v.1)
    ⟨M, fun U u => hM U u.1⟩
  have ed {U} (h : E.reg U) : E.d U = D.d U := Degree.d_of h
  have he : E.Closed := by
    have eq : E.hypograph = D.hypograph ∩ Prod.fst ⁻¹' S := by
      ext ⟨U,a⟩
      change (E.reg U ∧ a ≤ E.d U) ↔ (D.reg U ∧ a ≤ D.d U) ∧ U ∈ S
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨⟨h.1, h'.trans_eq (ed h)⟩, h.2⟩
      · rintro ⟨⟨h, h'⟩, hm⟩
        exact ⟨⟨h,hm⟩, h'.trans_eq (ed ⟨h,hm⟩).symm⟩
    unfold Degree.Closed
    exact eq ▸ hd.isClosed.inter (hc.preimage continuous_fst)
  have call : D.call = E.call := by
    funext t
    apply le_antisymm
    · apply full
      intro U h hm
      rw [← ed ⟨h,hm⟩]
      exact E.le_call ⟨h,hm⟩ t
    · apply E.call_le
      intro U h
      rw [ed h]
      exact D.le_call h.1 t
  have opt := he.opt_weak s
  have le : E.weak s ≤ D.weak s := by
    have ho : D.Opt s (E.weak s) := by
      refine D.opt_iff.mpr ⟨opt.reg.1, ?_⟩
      rw [← ed opt.reg, call]
      exact opt.eq
    exact le_sSup (s := {U | D.Opt s U}) ho
  have len : len (D.weak s) = len (E.weak s) := by
    rw [← neg_inj, ← hd.derivWithin_call_left, ← he.derivWithin_call_left, call]
  rw [← eq_of_len le len.le]
  exact opt.reg.2

lemma partial_continuous {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y → Z)
    (hf : Continuous (fun p : X × Y => f p.1 p.2)) (y : Y) :
    Continuous (fun x => f x y) :=
  hf.comp (continuous_id.prodMk (continuous_const (y := y)))

lemma continuous_disc {I : Input} {T : Trial I} {x y : I.S.Obj} (V : T.Cut y) :
    Continuous (fun U : T.Cut x => T.A.disc U V) :=
  partial_continuous (fun (U : T.Cut x) V => T.A.disc U V) T.A.continuous_disc V

namespace Assign.Best

variable {I : Input} {T : Trial I} {A : Assign T}
variable {x y : I.S.Obj}
variable [HasStart I]

lemma comap_mem (h : A.Best) (f : x ⟶ₚ y) {U} (hU : U ∈ A.kept y) :
    (T.A.model.map f).comap U ∈ A.kept x :=
  h.eval_mem (.inr (.inr (.inr f))) (T.A.model.map f).continuous_comap
    (fun _ => T.cost.comap_reg f) hU

lemma right_mem (h : A.Best) (z : I.S.Obj) {U} (hU : U ∈ A.kept x) :
    T.A.right z U ∈ A.kept (x ⊗ₚ z) :=
  h.eval_mem (.inr (.inr (.inl ⟨z,rfl⟩))) (T.A.continuous_right z)
    (fun _ => T.reg_right z) hU

lemma old_mem (h : A.Best) (U : (I.m.obj x).Cut) :
    T.A.old U ∈ A.kept x := by
  have hc := (A.closed_kept x).preimage (T.A.continuous_old (x := x))
  refine closure_minimal ?_ hc (I.dense x U)
  intro V hV
  obtain ⟨r⟩ := (inferInstance : Nonempty (Req I x))
  exact h.eval_get_mem (.inr (.inl V)) r (T.reg_old hV)

lemma top_mem (h : A.Best) (x : I.S.Obj) : ⊤ ∈ A.kept x := by
  have ht : T.A.old (x := x) ⊤ = ⊤ := T.A.act.cut_top
  rw [← ht]
  exact h.old_mem _

lemma bot_mem (h : A.Best) (x : I.S.Obj) : ⊥ ∈ A.kept x := by
  have hb : T.A.old (x := x) ⊥ = ⊥ := T.A.act.cut_bot
  rw [← hb]
  exact h.old_mem _

lemma map_mem (h : A.Best) (f : I.m.obj x ⟶ₒ I.m.obj y) {U} (hU : U ∈ A.kept x) :
    (T.A.act.map f).map U ∈ A.kept y :=
  haveI : T.A.act.Exact := by unfold Cat.Ambient.act; infer_instance
  retained_map_old I.m T.A.act (fun z V => V ∈ A.kept z)
    h.old_mem h.inf_mem h.sup_mem h.comap_mem f hU

lemma weak_mem (h : A.Best) {p : Penalty (T.Cut x)} (hp : A.Uses p) (s : ℝ) :
    ((T.cost.d x).penalize p).weak s ∈ A.kept x := by
  refine retained_weak _ ((T.cost.closed x).penalize p) _ (A.closed_kept x)
    (h.bot_mem x) (h.top_mem x) h.inf_mem h.sup_mem ?_ s
  intro t a ha
  apply call_le_of_tilt
  intro U hU
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨r, hr⟩ := h.single p hp t δ hδ (T' := T) id h (fun _ _ => rfl)
  rw [Penalty.push_id] at hr
  refine (hr U hU).trans (add_le_add ?_ le_rfl)
  have reg := h.reg.get r
  rw [tiltscore, ← Degree.d_penalize _ reg]
  exact ha _ reg (A.get_mem r)

lemma eval_closed (h : A.Best) (l : Label I x y) {U} (hU : U ∈ A.kept x) :
    T.eval l U ∈ A.kept y := by
  rcases l with ⟨⟨rfl⟩⟩ | (V|⟨z,rfl⟩|f)
  · exact hU
  · exact h.old_mem V
  · exact h.right_mem z hU
  · exact h.comap_mem f hU

lemma uses_refs (h : A.Best) (r : Req I x) : A.Uses (A.refs r) := by
  intro U hU
  obtain ⟨a, _, rfl⟩ := (Penalty.mem_push ..).mp hU
  exact h.eval_closed a.2.1 (A.get_mem a.2.2)

/-- Generator itself is a weak prefix for its own reference tilt. -/
lemma get_prefix (h : A.Best) (r : Req I x) :
    ((T.cost.d x).penalize (A.refs r)).weak (r.data.strike (len (A.get r))) =
      A.get r := by
  have reg := h.reg.get r
  apply weak_of_prize ((T.cost.d x).penalize (A.refs r)) r.data reg
    ((T.cost.closed x).penalize _).opt_weak
  intro U hU
  rw [Degree.d_penalize (T.cost.d x) hU, Degree.d_penalize _ reg]
  exact h.maximal r hU

/-! ## Discrepancy induction

Our outer induction is to prove `Holds i` for every request i.
That is, we simultaneously handle **all** conditionings against retained
references, and we derive vanishing against all retained cuts, not just
earlier generators. Within one step of this induction we first get
nonpositive discrepancy with all retained cuts (via designation), then a
propagation law for zero discrepancy through weak prefixes, then an inner
induction on all requests.
-/

variable [Trial.Ops] {i : Ix I}

lemma nonpos (h : A.Best) (ih : ∀ j < i, A.Holds j) {U} (hU : U ∈ A.kept x) :
    T.A.disc (A.pick i) U ≤ 0 := by
  obtain ⟨y, hy, e, _, _⟩ := I.exists_var x
  rw [← T.A.disc_iso _ e, T.A.disc_symm]
  exact h.disc_nonpos_good ih hy (h.map_mem e.hom hU)

lemma weak_nonpos (h : A.Best) (ih : ∀ j < i, A.Holds j)
    {p : Penalty (T.Cut x)} (hp : A.Uses p) (s : ℝ) :
    T.A.disc (((T.cost.d x).penalize p).weak s) (A.pick i) ≤ 0 := by
  rw [T.A.disc_symm]
  exact h.nonpos ih (h.weak_mem hp s)

lemma inf_zero (h : A.Best) (ih : ∀ j < i, A.Holds j)
    {U V} (hU : U ∈ A.kept x) (hV : V ∈ A.kept x)
    (hu : T.A.disc (A.pick i) U = 0) (hv : T.A.disc (A.pick i) V = 0) :
    T.A.disc (A.pick i) (U ⊓ V) = 0 := by
  refine le_antisymm (h.nonpos ih (h.inf_mem hU hV)) ?_
  have hs := T.A.disc_super (A.pick i) U V
  rw [hu, hv, add_zero] at hs
  exact hs.trans (add_le_of_nonpos_right (h.nonpos ih (h.sup_mem hU hV)))

lemma eval_zero (h : A.Best) (ih : ∀ j < i, A.Holds j)
    (l : Label I x y) {U} (hU : U ∈ A.kept x) (hu : T.A.disc U (A.pick i) = 0) :
    T.A.disc (T.eval l U) (A.pick i) = 0 := by
  rw [T.A.disc_symm] at hu ⊢
  rcases l with ⟨⟨rfl⟩⟩ | (V|⟨z,rfl⟩|f)
  · exact hu
  · exact T.A.disc_old T.vol_b _ V
  · exact (T.A.disc_right _ U z).trans (by rw [hu, zero_mul])
  · exact (T.A.disc_comap T.vol_b _ (I.m.map f) U).trans
      (h.inf_zero ih hU (h.old_mem _) hu (T.A.disc_old T.vol_b _ _))

lemma pick_zero (h : A.Best) (ih : ∀ j < i, A.Holds j) (k : Ix I) :
    T.A.disc (A.pick k) (A.pick i) = 0 := by
  induction k using WellFoundedLT.induction with
  | ind k inner =>
    -- k's weighted references have zero discrepancy by the inner induction.
    have hp := h.uses_refs k.node
    have hd (U) (hU : U ∈ A.refs k.node) : T.A.disc U (A.pick i) = 0 := by
      obtain ⟨a, ha, rfl⟩ := (Penalty.mem_push ..).mp hU
      exact h.eval_zero ih a.2.1 (A.get_mem a.2.2) (inner _ (ptr_lt ha))
    -- Thus its generator, itself a weak prefix, also has zero discrepancy.
    change T.A.disc (A.get k.node) _ = 0
    rw [← h.get_prefix k.node]
    exact h.disc_weak ih hp (h.weak_nonpos ih hp) hd _

lemma kept_zero (h : A.Best) (ih : ∀ j < i, A.Holds j) {U} (hU : U ∈ A.kept x) :
    T.A.disc U (A.pick i) = 0 :=
  A.kept_induction (isClosed_eq (continuous_disc (A.pick i)) continuous_const)
    (fun r => h.pick_zero ih r.idx) hU

theorem holds (h : A.Best) (k : Ix I) : A.Holds k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro x p hp _ _ C
    exact h.change_nonneg (h.weak_nonpos ih hp) (fun U hU => h.kept_zero ih (hp U hU)) C

theorem disc (h : A.Best) {U V} (hU : U ∈ A.kept x) (hV : V ∈ A.kept y) :
    T.A.disc U V = 0 := by
  refine A.kept_induction (isClosed_eq (continuous_disc V) continuous_const)
    (fun r => ?_) hU
  exact (T.A.disc_symm (A.get r) V).trans (h.kept_zero (fun j _ => h.holds j) hV)

end Assign.Best


/-! ## Completing the simultaneous choice theorem -/

open NNReal in
lemma product_bound (l r : Law) (s : ℝ)
    {ι : Type} [Fintype ι] (w y : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : ∀ t, mean w (fun j => max (y j - t) 0) ≤ l.call t) :
    mean w (fun j => r.call (s - y j)) ≤ (l * r).call s := by
  let a (j) : ℝ≥0 := ⟨w j, hw j⟩
  let bins : Law := ∑ j, a j • Law.dirac (y j)
  have hb : bins.call ≤ l.call := by
    intro t
    simp only [bins, Law.call_sum, Law.call_smul, Law.call_dirac]
    exact h t
  rw [mul_comm]
  refine le_trans ?_ (Law.call_mul_le_left r hb s)
  unfold bins
  rw [Finset.mul_sum, Law.call_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [mul_smul_comm, Law.call_smul, ← Law.shift, Law.call_shift]
    exact le_rfl

section
variable [Trial.Ops] {I : Input} {T : Trial I} {A : Assign T} [HasStart I]

lemma Assign.Best.upper (h : A.Best) : T.cost.CallUpper (fun x U => U ∈ A.kept x) := by
  intro x y p q hp hq s
  apply h.reverse h.holds hp hq
  intro e C
  have hp' := ((T.cost.closed x).penalize p).call_law
  have hq' := ((T.cost.closed y).penalize q).call_law
  rw [← hq']
  apply product_bound _ _ _ _ _ C.m_nonneg
  rw [hp']
  exact C.calls

end

public theorem bestKit [Trial.Ops] : BestKit where
  choose I start := by
    let : HasStart I := ⟨start⟩
    obtain ⟨T, A, h⟩ := Assign.exists_best I
    refine ⟨T, fun x U => U ∈ A.kept x, h.err, ?_, (by intro _ _ _ _; exact h.disc), ?_, ?_, ?_, h.upper⟩
    · exact {
        old := h.old_mem
        inf := h.inf_mem
        map := fun f => h.map_mem (I.m.map f)
        comap := h.comap_mem
        right := fun z => h.right_mem z
        closed := A.closed_kept
      }
    · intro x p hp t
      exact ⟨_, h.weak_mem hp t, ((T.cost.closed x).penalize p).opt_weak t⟩
    · exact fun _ _ => h.dense
    · intro x y U _ hU
      rw [T.d_top]
      exact ⟨T.reg_right y hU, T.d_right y hU⟩

end OAI.NumberTheory.BSD.C03.ExtD
