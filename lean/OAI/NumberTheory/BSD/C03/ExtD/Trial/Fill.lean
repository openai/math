module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Laws
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Spec
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Basic
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Conditioning
import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Ultra.TensorDesc
import OAI.NumberTheory.BSD.Cat.Ultra.Exists
import OAI.NumberTheory.BSD.Cat.Cyl.Disc
import OAI.NumberTheory.BSD.C09.Relax.Construct
import OAI.NumberTheory.BSD.C09.Relax.Upper
import OAI.NumberTheory.BSD.C11.H.Ultra.Scalar
import OAI.NumberTheory.RankCircuits.Cash.Field

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Cat.Ambient
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR Filter Topology

variable {ι : Type*} {S : AddSeed} {G : Stage} [G.Tensor] {M : S.Model G}

/-- A monoidal ultraproduct functor with links for the ambient data. -/
structure SuperLink (u : Ultrafilter ι) (A : ι → Ambient M) (B : Ambient M) where
  P : Transport (fun i => (A i).H) B.H
  [exactP : P.Exact]
  [monoidalP : P.Monoidal]
  ultra : P.Ultra u
  acc : P.Accompanies B.F (fun i => (A i).F)
  monoidal : acc.IsMonoidal
  b : P.Link (fun i => (A i).b) B.b

attribute [instance] SuperLink.exactP SuperLink.monoidalP

namespace SuperLink

variable {u : Ultrafilter ι} {A : ι → Ambient M} {B : Ambient M}

/-- Build a limit ambient, assuming ultraproduct existence on the ambient stages. -/
theorem ofUltra [Small.{1} ι] [UFree u]
    (hb : ∃ c : ℝ, ∀ᶠ i in (u : Filter ι), (A i).b.vol ≤ c)
    {D : Stage} [D.Tensor] [D.TensorFlat] [D.TensorVol]
    {P : Transport (fun i => (A i).H) D} [P.Exact] [P.Monoidal] (h : P.Ultra u) :
    ∃ B, Nonempty (SuperLink u A B) := by
  let : ∀ i, (A i).F.Vol := fun i => ⟨(A i).volF⟩
  let := h.full
  let := h.stage_bounded
  have b : P.adm (fun i => (A i).b) := by
    apply h.adm
    simpa only [Pi.one_apply, one_mul] using hb
  let B : Ambient M := {
    H := D
    F := P.diag _ (h.diag_adm (fun i => (A i).F))
    volF := (P.diag_vol _ _ h.toLimit).vol_obj
    b := P.obj b
  }
  exact ⟨B, ⟨{
    P := P
    ultra := h
    acc := P.diagAccompanies _ _
    monoidal := P.diag_isMonoidal _ _
    b := P.root b
  }⟩⟩

variable (L : SuperLink u A B)

include L in
theorem tendsto_vol : Tendsto (fun i => (A i).b.vol) u (𝓝 B.b.vol) := by
  simpa only [Pi.one_apply, one_mul] using L.ultra.tendsto_vol L.b

/-- The additive link data with background. -/
abbrev act : L.P.Accompanies B.act (fun i => (A i).act) where
  app X := L.b.tens (L.acc.app X)
  rel_map f := L.b.rel_id.tens (L.acc.rel_map f)

/-- The links of model objects with background. -/
abbrev model (x : S.Obj) : L.P.Link (fun i => (A i).obj x) (B.obj x) :=
  L.act.app (M.obj x)

/-- The links of model objects with no background. -/
abbrev plain (x : S.Obj) : L.P.Link (fun i => (A i).plain.obj x) (B.plain.obj x) :=
  L.acc.app (M.obj x)

variable {x y : S.Obj}

theorem rel_old (U : (M.obj x).Cut) :
    (L.model x).relCut (fun i => (A i).old U) (B.old U) :=
  L.act.rel_cut U

theorem rel_map (f : x ⟶ₚ y) :
    (L.model x).relHom (L.model y) (fun i => (A i).model.map f) (B.model.map f) :=
  L.act.rel_map (M.map f)

theorem rel_mapIso (f : x ≅ₚ y) :
    (L.model x).relIso (L.model y) (fun i => (A i).model.mapIso f) (B.model.mapIso f) :=
  L.rel_map _

theorem rel_prodIso (x y : S.Obj) :
    (L.model _).relIso ((L.model x).prod (L.model y))
      (fun i => (A i).model.prodIso x y) (B.model.prodIso x y) :=
  (L.rel_map (S.fst x y)).prod (L.rel_map (S.snd x y))

variable [S.Tensor] [M.Monoidal]

theorem rel_plainIso (x y : S.Obj) :
    (L.plain (x ⊗ₚ y)).relIso ((L.plain x).tens (L.plain y))
      (fun i => (A i).plainIso x y) (B.plainIso x y) :=
  (L.acc.rel_mapIso (M.tensIso x y)).trans (L.monoidal.rel_tens _ _)

theorem rel_rightIso (x y : S.Obj) :
    (L.model (x ⊗ₚ y)).relIso ((L.model x).tens (L.plain y))
      (fun i => (A i).rightIso x y) (B.rightIso x y) :=
  (L.b.rel_refl.tens (L.rel_plainIso x y)).trans
    (L.b.rel_assoc (L.plain x) (L.plain y)).symm

theorem rel_right {P : ∀ i, ((A i).obj x).Cut} {p : (B.obj x).Cut}
    (h : (L.model x).relCut P p) (y : S.Obj) :
    (L.model (x ⊗ₚ y)).relCut (fun i => (A i).right y (P i)) (B.right y p) :=
  (L.rel_rightIso x y).symm.hom.map
    (((L.model x).rel_incl h).tens (L.plain y).rel_id).range

theorem rel_left {P : ∀ i, ((A i).obj y).Cut} {p : (B.obj y).Cut}
    (h : (L.model y).relCut P p) (x : S.Obj) :
    (L.model (x ⊗ₚ y)).relCut (fun i => (A i).left x (P i)) (B.left x p) :=
  (L.rel_map (S.braid y x).hom).map (L.rel_right h x)

theorem rel_weave {P Q : ∀ i, ((A i).obj x).Cut} {p q : (B.obj x).Cut}
    (h : (L.model x).relCut P p) (k : (L.model x).relCut Q q) (U : (M.obj y).Cut) :
    (L.model (x ⊗ₚ y)).relCut (fun i => (A i).weave (P i) (Q i) U) (B.weave p q U) :=
  (L.rel_right h y).sup ((L.rel_right k y).inf (L.rel_left (L.rel_old U) x))

end SuperLink
end OAI.NumberTheory.BSD.Cat.Ambient

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR Filter Topology

variable {I : Input} {ι : Type 1}

/-- Ambient limit and relaxed costs. -/
structure Converges (u : Ultrafilter ι) (T : ι → Trial I) where
  A : Cat.Ambient I.m
  L : Cat.Ambient.SuperLink u (fun i => (T i).A) A
  c : Costs A.model
  relax x : ((L.model x).rLim L.ultra).Relax (fun i => (T i).cost.d x) (c.d x)
  vanish : Tendsto (fun i => (T i).err) u (𝓝 0)

namespace Converges

variable {u : Ultrafilter ι} {T : ι → Trial I} (R : Converges u T)
variable {x y : I.S.Obj}

/-! ### Rank limits and relaxation -/

abbrev r (x : I.S.Obj) := (R.L.model x).rLim R.L.ultra

/-- Limit of trial cuts. -/
abbrev lim : (∀ i, (T i).Cut x) → (R.A.obj x).Cut := (R.r x).lim

theorem vol_b : R.A.b.vol = 1 := by
  refine tendsto_nhds_unique R.L.tendsto_vol ?_
  simp only [Trial.vol_b]; exact tendsto_const_nhds

theorem tendsto_len (U : ∀ i, (T i).Cut x) :
    Tendsto (fun i => len (U i)) u (𝓝 (len (R.lim U))) := by
  simpa only [Pi.one_apply, one_mul] using (R.r x).tendsto_len U

theorem tendsto_dist (U V : ∀ i, (T i).Cut x) :
    Tendsto (fun i => dist (U i) (V i)) u (𝓝 (dist (R.lim U) (R.lim V))) := by
  simpa only [Pi.one_apply, one_mul, dist_eq_d1] using (R.r x).tendsto_d1_dist U V

theorem d_lim (U : ∀ i, (T i).Cut x) {a : ι → ℝ} {b : ℝ}
    (ha : Tendsto a u (𝓝 b))
    (h : ∀ᶠ i in (u : Filter ι),
      ((T i).cost.d x).reg (U i) ∧ a i ≤ ((T i).cost.d x).d (U i)) :
    (R.c.d x).reg (R.lim U) ∧ b ≤ (R.c.d x).d (R.lim U) := by
  apply (R.c.d x).coe_le_extd.mp
  apply (R.relax x).upper
  intro s hs
  filter_upwards [ha.eventually (le_mem_nhds hs), h] with i h₁ h₂
  rw [Pi.one_apply, one_mul]
  exact ⟨h₂.1, le_trans h₁ h₂.2⟩

/-- Recovery sequences. -/
abbrev recovers (U : ∀ i, (T i).Cut x) : Prop :=
  (R.r x).Rec (fun i => (T i).cost.d x) (R.c.d x) U

theorem tendsto_d {U : ∀ i, (T i).Cut x} (h : R.recovers U) :
    Tendsto (fun i => ((T i).cost.d x).d (U i)) u (𝓝 ((R.c.d x).d (R.lim U))) := by
  simpa only [Pi.one_apply, one_mul] using h.tendsto

theorem recover {U : (R.A.obj x).Cut} (h : (R.c.d x).reg U) :
    ∃ V : ∀ i, (T i).Cut x, R.lim V = U ∧ R.recovers V :=
  (R.relax x).recover h

theorem d_top (x : I.S.Obj) : (R.c.d x).d ⊤ = (I.cost.d x).d ⊤ := by
  have h := R.tendsto_d (R.relax x).rec_top
  simp only [lim, (R.r x).lim_top] at h
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => ((T i).d_top x).symm)

theorem good (hx : I.good x) : (R.c.d x).Bounded 0 := by
  have hd (U) (h : (R.c.d x).reg U) : (R.c.d x).d U ≤ 0 := by
    obtain ⟨V,rfl,hV⟩ := R.recover h
    have t := R.vanish.mul (R.tendsto_len V)
    rw [zero_mul] at t
    exact le_of_tendsto_of_tendsto (R.tendsto_d hV) t
      (hV.eventually_reg.mono fun i => ((T i).good hx).upper)
  exact ⟨le_rfl, fun {U} h => by
    cash only [hd U h, R.d_top x, I.good_top hx], fun {U} h => by cash only [hd U h]⟩

/-! ### Variation

For any regular representatives of a regular cut (even non-recovering),
differences of degrees under a variation pass to the limit. To get the
upper bound on the differences, compare against recovering representatives
of the limit cut; the Lipschitz error tends to zero. Also apply in reverse.
-/

section

variable {R} {E : ∀ i, (T i).A.obj x ≅ₒ (T i).A.obj y}
  {e : R.A.obj x ≅ₒ R.A.obj y} {k : ℝ}
  (hl : (R.L.model x).relIso (R.L.model y) E e)
  (hv : ∀ i, (T i).cost.Var x y (E i) k)

include hl hv

/-- Comparison inequality; doubles as the regularity check by testing with
the bottom representative. -/
private theorem comparison {U : (R.A.obj x).Cut} (hU : (R.c.d x).reg U)
    (V : ∀ i, (T i).Cut x) (δ : ℝ)
    (hV : ∀ᶠ i in (u : Filter ι), ((T i).cost.d x).reg (V i) ∧
      δ ≤ ((T i).cost.d y).d ((E i).hom.map (V i)) - ((T i).cost.d x).d (V i)) :
    (R.c.d y).reg (e.hom.map U) ∧
    δ - k * dist (R.lim V) U + (R.c.d x).d U ≤ (R.c.d y).d (e.hom.map U) := by
  obtain ⟨W,rfl,hW⟩ := R.recover hU
  have he : R.lim (fun i => (E i).hom.map (W i)) = e.hom.map (R.lim W) :=
    hl.hom.map ((R.L.model x).rel_cut W)
  rw [← he]
  apply R.d_lim _ ((tendsto_const_nhds.sub ((R.tendsto_dist V W).const_mul k)).add
    (R.tendsto_d hW))
  filter_upwards [hW.eventually_reg, hV] with i hw h
  refine ⟨((hv i).reg _).mpr hw, ?_⟩
  cash only [h.2, (hv i).lip _ _ h.1 hw]

private theorem reg_var {U : (R.A.obj x).Cut} (hU : (R.c.d x).reg U) :
    (R.c.d y).reg (e.hom.map U) := by
  refine (comparison hl hv hU (fun _ => ⊥) 0 ?_).1
  exact .of_forall fun i =>
    ⟨Degree.reg_bot _, by rw [Obj.Hom.map_bot, Degree.d_bot, Degree.d_bot, sub_self]⟩

private theorem var_upper (U : ∀ i, (T i).Cut x)
    (hU : ∀ᶠ i in (u : Filter ι), ((T i).cost.d x).reg (U i))
    (h : (R.c.d x).reg (R.lim U))
    (δ : ℝ) (hδ : δ > (R.c.d y).d (e.hom.map (R.lim U)) - (R.c.d x).d (R.lim U)) :
    ∀ᶠ i in (u : Filter ι),
      ((T i).cost.d y).d ((E i).hom.map (U i)) - ((T i).cost.d x).d (U i) < δ := by
  by_contra hn
  apply (not_le_of_gt hδ)
  rw [le_sub_iff_add_le]
  have claim := comparison hl hv h U δ
  rw [dist_self, mul_zero, sub_zero] at claim
  refine (claim (hU.and ?_)).2
  exact Eventually.mono (Ultrafilter.compl_mem_iff_notMem.mpr hn) (fun _ h => le_of_not_gt h)

theorem tendsto_diff (U : ∀ i, (T i).Cut x)
    (hU : ∀ᶠ i in (u : Filter ι), ((T i).cost.d x).reg (U i))
    (h : (R.c.d x).reg (R.lim U)) :
    Tendsto (fun i => ((T i).cost.d y).d ((E i).hom.map (U i)) - ((T i).cost.d x).d (U i)) u
      (𝓝 ((R.c.d y).d (e.hom.map (R.lim U)) - (R.c.d x).d (R.lim U))) := by
  refine tendsto_order.mpr ⟨?_, var_upper hl hv U hU h⟩
  intro δ hδ
  have he : R.lim (fun i => (E i).hom.map (U i)) = e.hom.map (R.lim U) :=
    hl.hom.map ((R.L.model x).rel_cut U)
  refine (var_upper hl.symm (fun i => (hv i).symm) (fun i => (E i).hom.map (U i))
    (hU.mono fun i => ((hv i).reg _).mpr)
    (he.symm ▸ reg_var hl hv h) (-δ) ?_).mono ?_
  · rw [he, e.symm_hom_map]
    cash only [hδ]
  · intro i hi
    rw [(E i).symm_hom_map] at hi
    cash only [hi]

theorem var_lim : R.c.Var x y e k where
  nonneg := by
    obtain ⟨i,_⟩ := (eventually_true (f := (u : Filter ι))).exists
    exact (hv i).nonneg
  reg U := by
    refine ⟨fun h => ?_, reg_var hl hv⟩
    have h' := reg_var hl.symm (fun i => (hv i).symm) h
    rwa [e.symm_hom_map] at h'
  lip U V hU hV := by
    obtain ⟨P,rfl,hP⟩ := R.recover hU
    obtain ⟨Q,rfl,hQ⟩ := R.recover hV
    refine le_of_tendsto_of_tendsto
      ((tendsto_diff hl hv P hP.eventually_reg hU).sub
        (tendsto_diff hl hv Q hQ.eventually_reg hV)).abs
      ((R.tendsto_dist P Q).const_mul k) ?_
    filter_upwards [hP.eventually_reg, hQ.eventually_reg] with i using (hv i).lip _ _

end

theorem var {e k} (he : I.cost.StableVar x y e k) :
    R.c.Var x y (R.A.act.mapIso e) k :=
  var_lim (R.L.act.rel_mapIso e) (fun i => (T i).var he)

/-! ### The mixed rule -/

theorem pair {x : I.S.Obj} {p q : (R.A.obj x).Cut}
    (hp : (R.c.d x).reg p) (hq : (R.c.d x).reg q) (h : p ≤ q) :
    ∃ (P Q : ∀ i, (T i).Cut x), R.lim P = p ∧ R.lim Q = q ∧ R.recovers P ∧ R.recovers Q ∧
      ∀ᶠ i in (u : Filter ι), P i ≤ Q i := by
  obtain ⟨P,rfl,hP⟩ := R.recover hp
  obtain ⟨Q,rfl,hQ⟩ := R.recover hq
  exact ⟨P, fun i => P i ⊔ Q i, rfl, ((R.r x).lim_sup P Q).trans (sup_eq_right.mpr h),
    hP, (R.relax x).rec_sup hP hQ h, .of_forall fun _ => le_sup_left⟩

private theorem map_weave {x y y' : I.S.Obj} (A : Cat.Ambient I.m) (P Q : (A.obj x).Cut)
    (e : I.m.obj y ≅ₒ I.m.obj y') (U : (I.m.obj y).Cut) :
    (A.act.mapIso (I.m.tensMapIso (.refl (I.m.obj x)) e)).hom.map (A.weave P Q U) =
      A.weave P Q (e.hom.map U) := A.map_weave ..

theorem lim_weave (P Q : ∀ i, (T i).Cut x) (U : (I.m.obj y).Cut) :
    R.lim (fun i => (T i).A.weave (P i) (Q i) U) = R.A.weave (R.lim P) (R.lim Q) U :=
  R.L.rel_weave ((R.L.model x).rel_cut P) ((R.L.model x).rel_cut Q) U

theorem weave {p q U}
    (hp : (R.c.d x).reg p) (hq : (R.c.d x).reg q) (h : p ≤ q) (hU : (I.cost.d y).reg U) :
    (R.c.d (x ⊗ₚ y)).reg (R.A.weave p q U) ∧
    (R.c.d x).d p * (I.m.obj y).vol + len p * (I.cost.d y).d ⊤ +
      ((R.c.d x).d q - (R.c.d x).d p) * len U + (len q - len p) * (I.cost.d y).d U ≤
      (R.c.d (x ⊗ₚ y)).d (R.A.weave p q U) := by
  obtain ⟨P,Q,rfl,rfl,hP,hQ,le⟩ := R.pair hp hq h
  rw [← R.lim_weave P Q]
  apply R.d_lim _ (((((R.tendsto_d hP).mul_const _).add ((R.tendsto_len P).mul_const _)).add
    (((R.tendsto_d hQ).sub (R.tendsto_d hP)).mul_const _)).add
    (((R.tendsto_len Q).sub (R.tendsto_len P)).mul_const _))
  filter_upwards [hP.eventually_reg, hQ.eventually_reg, le] with i p q h
  exact ⟨(T i).reg_weave p q h hU, (T i).d_weave p q h hU⟩

/-- The invariance of mixed excess also passes, using that variation
differences pass without requiring recovering representatives. -/
theorem var_weave {y' e k p q U} (he : I.cost.StableVar y y' e k)
    (hp : (R.c.d x).reg p) (hq : (R.c.d x).reg q) (h : p ≤ q) (hU : (I.cost.d y).reg U) :
    (R.c.d (x ⊗ₚ y')).d (R.A.weave p q (e.hom.map U)) -
      (R.c.d (x ⊗ₚ y)).d (R.A.weave p q U) =
    len p * ((I.cost.d y').d ⊤ - (I.cost.d y).d ⊤) +
      (len q - len p) * ((I.cost.d y').d (e.hom.map U) - (I.cost.d y).d U) := by
  obtain ⟨P,Q,rfl,rfl,hP,hQ,le⟩ := R.pair hp hq h
  rw [← map_weave, ← R.lim_weave]
  refine tendsto_nhds_unique (tendsto_diff (R.L.act.rel_mapIso _)
    (fun i => (T i).var (he.whisker x)) _ ?_ ?_) ?_
  · filter_upwards [hP.eventually_reg, hQ.eventually_reg, le] with i p q h
    exact (T i).reg_weave p q h hU
  · rw [R.lim_weave]
    exact (R.weave hp hq h hU).1
  · apply (((R.tendsto_len P).mul_const _).add
      (((R.tendsto_len Q).sub (R.tendsto_len P)).mul_const _)).congr'
    filter_upwards [hP.eventually_reg, hQ.eventually_reg, le] with i p q h
    rw [map_weave]
    exact ((T i).var_weave he p q h hU).symm

include R in
/-- The limiting costs yield a trial. -/
theorem limit : Nonempty (Limit u T) :=
  ⟨{
    trial := {
      A := R.A
      vol_b := R.vol_b
      cost := R.c
      err := 0
      err_nonneg := le_rfl
      err_le_one := zero_le_one
      d_top := R.d_top
      good := R.good
      var := R.var
      reg_weave hp hq h hU := (R.weave hp hq h hU).1
      d_weave hp hq h hU := (R.weave hp hq h hU).2
      var_weave := R.var_weave
    }
    err := rfl
    lim := R.lim
    len_lim := R.tendsto_len
    lim_old U := R.L.rel_old U
    lim_inf {x} := (R.r x).lim_inf
    lim_right {x} y U := R.L.rel_right ((R.L.model x).rel_cut U) y
    lim_comap {_ y} f U := (R.L.rel_map f).comap ((R.L.model y).rel_cut U)
    d_lim := R.d_lim
  }⟩

end Converges

/-- There are no tails: the slopes are uniformly bounded on each expression. -/
theorem tails (u : Ultrafilter ι) (T : ι → Trial I) (x : I.S.Obj) :
    Degree.Tails u 1 (fun i => (T i).cost.d x) := by
  rw [Degree.tails_iff]
  obtain ⟨c,_,h⟩ := bounded_exists I x
  intro ε hε
  refine ⟨c, .of_forall fun i => ?_⟩
  rw [(h (T i)).call le_rfl, (h (T i)).put le_rfl, add_zero, mul_zero]
  exact hε.le

/-- Relaxed trial limit given an ambient limit. -/
theorem limitOfLink {u : Ultrafilter ι} [UFree u] {T : ι → Trial I}
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι), (T i).err ≤ ε)
    (A : Cat.Ambient I.m) (L : Cat.Ambient.SuperLink u (fun i => (T i).A) A) :
    Nonempty (Limit u T) := by
  have h (x : I.S.Obj) := ((L.model x).rLim L.ultra).relax_spec (tails u T x)
  refine Converges.limit {
    A := A
    L := L
    c := {
      d := _
      closed x := (h x).closed
      prod := ?_
      iso := ?_
    }
    relax := h
    vanish := ?_
  }
  · intro x y U V
    rw [AddSeed.Model.prodCut, ← Obj.Iso.cut_eq_map]
    apply (h x).prod_extd_iso (h y) (h _) (L.rel_prodIso x y)
    exact .of_forall fun i p q => by rw [Obj.Iso.cut_eq_map]; exact (T i).cost.prod p q
  · intro x y e U
    rw [← Obj.Iso.cut_eq_map]
    apply (h x).iso_extd (h y) (L.rel_mapIso e)
    exact .of_forall fun i p => by rw [Obj.Iso.cut_eq_map]; exact (T i).cost.iso e p
  · refine tendsto_order.mpr ⟨fun _ h => .of_forall fun i => h.trans_le (T i).err_nonneg, ?_⟩
    intro t ht
    obtain ⟨δ,hδ,hδt⟩ := exists_between ht
    exact (hv _ hδ).mono fun _ h => lt_of_le_of_lt h hδt

end OAI.NumberTheory.BSD.C03.ExtD.Trial

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage Obj HeckeWeil.AR

public theorem ambientLaws : Laws where
  rii_nat {I} A x {_ _} f := by
    have h := (A.rightIso_sq (I.m.obj x).id f).w
    rw [A.act.map_id] at h
    exact h
  rii_assoc A := A.rightIso_assoc
  rii_old A x := A.map_rightIso_left_old x
  right_right A _ := A.right_assoc
  right_left A x _ := A.middle_assoc x
  left_left A x y _ := A.left_assoc x y
  left_old {_} A x {_} U := by rw [Iso.hom_comap_eq]; exact A.left_old x U
  right_le {_} A {_ _ _} U f := by rw [← Hom.gc]; exact A.map_right_le U f
  left_comap A x := A.left_comap_model x
  len_old {_} A hb {_} U := by rw [A.len_old, hb, one_mul]
  len_weave A := A.len_weave
  len_right A := A.len_right
  len_left A x := A.len_left x
  right_inf A := A.right_inf
  left_inf A x := A.left_inf x
  right_sup A := A.right_sup
  right_bot A _ _ := A.right_bot
  right_top A _ _ := A.right_top

public theorem ops [Laws] : Ops where
  condition := condition
  limit u T free hv := by
    let : UFree u := ⟨free⟩
    obtain ⟨D,-,-,P,_,h⟩ := Transport.exists_ultra (fun i => (T i).A.H) u
    obtain ⟨_,⟨_⟩,_⟩ := h.exists_tensor
    let := h.presents.tensorFlat
    obtain ⟨A,⟨L⟩⟩ := Cat.Ambient.SuperLink.ofUltra (A := fun i => (T i).A)
      ⟨1,.of_forall fun i => (T i).vol_b.le⟩ h
    exact limitOfLink hv A L

end OAI.NumberTheory.BSD.C03.ExtD.Trial
