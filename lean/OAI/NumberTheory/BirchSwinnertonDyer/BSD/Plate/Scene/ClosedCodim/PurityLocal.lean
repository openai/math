module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.LocalSupport.LocalSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Point
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Suspension

/-!
# Local purity

A probe through y scans a stalk class. On a normal tile, the class
represented by the transverse point class of coefficient m scans
to the point class of coefficient m for **every** probe through y.
Every stalk class has such a representation (for a sufficiently
small tile). Consequently every scan is an isomorphism, and all
agree on coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim

open Function Set _root_.Topology Topology Sing Sing.LocalSupport TopologicalSpace

variable {X Y Z : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {C : Scene X} {E : Scene Y} {i : Y → X} {c : ℕ}
  (h : E.ClosedCodim C i c)
  {D : Scene Z} {q : Z → X} {z : Z} {y : Y}
  {M : Type} [AddCommGroup M]

abbrev cm : CMap Y X := ⟨i,h.hol.continuous⟩
abbrev localH (M : Type) [AddCommGroup M] := (L h.cm M).H

variable {h}

abbrev Probe.readout (t : h.Probe D q z y) (M : Type) [AddCommGroup M] :
    ((h.localH M).stalk y).Hom (BettiIn {z} M) :=
  (scan h.cm t.hol.continuous t.sub t.comm M).H

theorem Probe.crop {U : Opens Z} (w : U)
    (t : h.Probe D q w y) (a) (m : M)
    (e : (t.cut (u := w)).readout M a = (D.cut U).orientation.point w m) :
    t.readout M a = D.orientation.point w.val m := by
  have := D.metrizableSpace
  have j := U.isOpenEmbedding'
  apply (kPullIn_singleton_qi j w M).injective
  have t' := t.cut (u := w)
  refine (kPull_scan_H h.cm t.hol.continuous t.sub t.comm j.continuous
    (fiberAt j.injective w).subset t'.sub t'.comm a).trans (e.trans ?_)
  rw [orientation_cut]
  exact ((D.orientation.cut U).kPullIn_point D.orientation j.continuous (fiberAt j.injective w)
    (D.orientation.preserves_cut U w) m).symm

/-- Normalized by coefficient m. -/
def Reads (a : (h.localH M).stalk y) (m : M) : Prop :=
  ∀ ⦃Z : Type⦄ [TopologicalSpace Z] {D : Scene Z} {q : Z → X} {z : Z}
    (t : h.Probe D q z y), t.readout M a = D.orientation.point z m

namespace Tile

variable (e : Tile h)

abbrev foot : Set (e.N × e.T) := Prod.fst ⁻¹' {e.b}

theorem preimage : e.f ⁻¹' range h.cm = e.foot :=
  Set.ext fun p => e.mem p

noncomputable abbrev stamp (m : M) : BettiIn e.foot M :=
  (kPullIn continuous_fst subset_rfl M).H (e.B.orientation.point e.b m)

theorem stamp_surjective (M : Type) [AddCommGroup M] :
    Surjective (e.stamp (M := M)) := by
  have := e.B.t2
  have := (e.A.prod e.B).metrizableSpace
  let sw := Homeomorph.prodComm e.N e.T
  let s : Set (e.T × e.N) := Prod.snd ⁻¹' {e.b}
  have q : (kPullIn sw.continuous (show sw ⁻¹' s ⊆ e.foot from subset_rfl) M).QI :=
    kPullIn_qi sw.isOpenEmbedding (isClosed_singleton.preimage continuous_snd)
      (fun _ _ => sw.surjective _) rfl M
  intro a
  obtain ⟨a,rfl⟩ := q.surjective a
  obtain ⟨a,rfl⟩ := (kPullIn_snd_qi e.T isClosed_singleton M).surjective a
  obtain ⟨m,rfl⟩ := (e.B.orientation.point_bijective e.b M).surjective a
  refine ⟨m, ?_⟩
  rw [kPull_kPull_H]

variable [MetrizableSpace X]

abbrev mark (y) (m : M) : (h.localH M).stalk y :=
  (place h.cm h.closed e.emb e.preimage y M).H (e.stamp m)

theorem good_mark (hy : i y ∈ range e.f) (m : M) :
    (h.localH M).Good y (fun v => e.mark v m) :=
  place_good_H h.cm h.closed e.emb e.preimage hy (e.stamp m)

lemma readout_mark_inside (m : M)
    (t : h.Probe D q z y) (hq : range q ⊆ range e.f) :
    t.readout M (e.mark y m) = D.orientation.point z m := by
  obtain ⟨_,q',-,he,t'⟩ := e.factor t hq
  have hs : q' ⁻¹' e.foot = {z} := by
    rw [← e.preimage, ← preimage_comp]
    subst q; exact t.preimage_eq
  refine (scan_place_H h.cm t.hol.continuous t.sub t.comm h.closed e.emb e.preimage
    t'.hol.continuous hs.subset he (e.stamp m)).trans ?_
  rw [stamp,kPull_kPull_H]
  exact D.orientation.kPullIn_point e.B.orientation t'.hol.fst.continuous hs
    ((t'.hol.fst z).preservesAt t'.fst_bijective) m

theorem reads_mark (hy : i y ∈ range e.f) (m : M) :
    Reads (e.mark y m) m := by
  intro Z _ D q z t
  let U : Opens Z := ⟨_,e.emb.isOpen_range.preimage t.hol.continuous⟩
  apply Probe.crop (⟨z,show q z ∈ _ from t.comm.symm ▸ hy⟩ : U) t
  apply readout_mark_inside
  rintro _ ⟨w,rfl⟩; exact w.2

end Tile

lemma Reads.sub {a b : (h.localH M).stalk y} {m n : M} (ha : Reads a m) (hb : Reads b n) :
    Reads (a-b) (m-n) := by
  intro Z _ D q z t
  rw [map_sub,map_sub,ha t,hb t]

variable [OpenLC Y]

lemma via_probe (y) {P : Prop}
    (go : ∀ {Z : Type} [TopologicalSpace Z] {D : Scene Z} {q : Z → X} {z : Z},
      h.Probe D q z y → P) : P := by
  obtain ⟨e,t,rfl,_⟩ := h.tile (y := y) Filter.univ_mem
  exact go (e.probe t)

lemma Reads.unique {a : (h.localH M).stalk y} {m n : M} (ha : Reads a m) (hb : Reads a n) :
    m = n := by
  refine via_probe (h := h) y ?_
  intro Z _ D q z t
  exact (D.orientation.point_bijective z M).injective ((ha t).symm.trans (hb t))

lemma represented [MetrizableSpace X] (a : (h.localH M).stalk y) :
    ∃ (e : Tile h) (m : M), i y ∈ range e.f ∧ e.mark y m = a := by
  obtain ⟨_,hW,go⟩ := place_cover h.cm h.closed a
  obtain ⟨e,t,rfl,hsub⟩ := h.tile (y := y) hW
  have hy : i (e.g t) ∈ range e.f := ⟨_,e.comm t⟩
  obtain ⟨b,rfl⟩ := go e.emb e.preimage hy hsub
  obtain ⟨m,rfl⟩ := e.stamp_surjective M b
  exact ⟨e,m,hy,rfl⟩

lemma Reads.zero {a : (h.localH M).stalk y} (ha : Reads a (0:M)) : a = 0 := by
  have := C.metrizableSpace
  obtain ⟨e,m,hy,rfl⟩ := represented a
  rw [(e.reads_mark hy m).unique ha]
  simp [Tile.mark, Tile.stamp]

lemma Reads.ext {a b : (h.localH M).stalk y} {m : M} (ha : Reads a m) (hb : Reads b m) :
    a = b :=
  sub_eq_zero.mp (Reads.zero (by simpa only [sub_self] using ha.sub hb))

lemma exists_reads (a : (h.localH M).stalk y) : ∃ m, Reads a m := by
  have := C.metrizableSpace
  obtain ⟨e,m,hy,rfl⟩ := represented a
  exact ⟨_,e.reads_mark hy m⟩

variable (h)

lemma reads_surjective (y : Y) (m : M) : ∃ a : (h.localH M).stalk y, Reads a m := by
  have := C.metrizableSpace
  obtain ⟨e,t,rfl,_⟩ := h.tile (y := y) Filter.univ_mem
  exact ⟨_,e.reads_mark ⟨_,e.comm t⟩ m⟩

variable {h}

lemma Probe.readout_bijective (t : h.Probe D q z y) (M : Type) [AddCommGroup M] :
    Bijective (t.readout M) := by
  constructor
  · intro a b e
    obtain ⟨m,hm⟩ := exists_reads a
    obtain ⟨n,hn⟩ := exists_reads b
    obtain rfl := (D.orientation.point_bijective z M).injective
      ((hm t).symm.trans (e.trans (hn t)))
    exact hm.ext hn
  · intro b
    obtain ⟨m,rfl⟩ := (D.orientation.point_bijective z M).surjective b
    obtain ⟨a,ha⟩ := h.reads_surjective y m
    exact ⟨a,ha t⟩

variable (h)

lemma local_deg (a : (h.localH M).stalk y) :
    ((h.localH M).stalk y).Deg (2*(c:ℤ)) a := by
  refine via_probe (h := h) y ?_
  intro Z _ D q z t
  obtain ⟨m,e⟩ := exists_reads a
  refine (t.readout M).deg_of₀ (t.readout_bijective M).injective ?_
  rw [e t]
  exact (D.orientation.deg_point z m).cast (by rw [← D.two_cdim, t.dim]; simp)

lemma local_GE : (h.localH M).GE (2*(c:ℤ)) :=
  fun _ _ hi a ha => ha.eq.symm.trans ((h.local_deg a).eq_zero hi.ne)

lemma local_section (m : M) :
    ∃ s : (h.localH M).Γ, ∀ y, Reads (s y) m := by
  have := C.metrizableSpace
  choose a ha using fun y => h.reads_surjective y m
  refine ⟨Sheaf.Γ.mk a (fun y => ?_) (DG.joint_of_deg _ (fun _ => h.local_deg _)), ha⟩
  obtain ⟨e,t,rfl,_⟩ := h.tile (y := y) Filter.univ_mem
  have hy : i (e.g t) ∈ range e.f := ⟨_,e.comm t⟩
  refine (e.good_mark hy m).congr ?_
  filter_upwards [(e.emb.isOpen_range.preimage h.hol.continuous).mem_nhds hy] with y hy
  exact (e.reads_mark hy m).ext (ha y)

lemma local_action {b : (h.localH ℤ).stalk y} (hb : Reads b 1)
    (M : Type) [AddCommGroup M] :
    Bijective (fun a =>
      (action h.cm (AddMonoidHom.smul.flip : M →+ ℤ →+ M) y).H a b) := by
  have := C.openLC
  let p := (AddMonoidHom.smul.flip : M →+ ℤ →+ M)
  refine via_probe (h := h) y ?_
  intro Z _ D q z t
  apply (Bijective.of_comp_iff _ (germ_bCnst_bijective h.cm (M := M) y)).mp
  apply ((t.readout_bijective M).of_comp_iff' _).mp
  refine Eq.mpr (congrArg Bijective ?_) (D.orientation.point_bijective z M)
  funext m
  rw [comp_apply,comp_apply]
  exact (scan_action_bCnst h.cm t.hol.continuous t.sub t.comm p m b).trans (by
    change (kCoeff _ (p m)).H (t.readout ℤ b) = _
    rw [hb t,Stage.Orientation.kCoeff_point]
    simp [p])

/-! ## Globalization -/

private theorem qi_right {A B D : DG} (p : A.Pair B D)
    {k} (b) (db : B.Deg k b) (hb : B.Cycle b) :
    (p.right b db hb).QI ↔ Bijective (fun a => p.H a (B.cl b hb)) := by
  rw [DG.Hom.qi_iff,DG.Pair.H_right]
  let f := fun a => p.H a (B.cl b hb)
  have q : Bijective (A.H.par k) := Involutive.bijective (A.H.par_par k)
  refine Eq.to_iff (congrArg Bijective ?_) |>.trans (q.of_comp_iff f)
  funext x; rw [DG.Pair.right_apply]; rfl

private theorem sheaf_right {A B D : Sheaf X} (p : A.Pair B D)
    (ha : A.Flabby) (hd : D.Flabby)
    {k b} (db : B.Γ.H.Deg k b)
    (h : ∀ x, Bijective (fun a => (p x).H a (B.edgeΓ b x))) :
    Bijective (fun a => p.Γ.H a b) := by
  obtain ⟨c,hc,dc,rfl⟩ := db.exists_cl
  rw [← qi_right p.Γ c dc hc, ← Sheaf.Pair.right_Γ]
  have hs : (p.right c dc hc).QI := fun x => by
    have e := h x
    rw [Sheaf.edgeΓ_cl] at e
    exact (qi_right (p x) _ ((B.eval x).deg₀ dc) ((B.eval x).cycle hc)).mpr e
  exact hs.Γ_flabby ha hd

omit [OpenLC Y] in
def inspect : (BettiIn (range i) ℤ).Hom (h.localH ℤ).Γ :=
  (L h.cm ℤ).edgeΓ.comp (toL h.cm ℤ).H

omit [OpenLC Y] in
lemma inspect_readout (t : h.Probe D q z y) (a) :
    t.readout ℤ (h.inspect a y) = (kPullIn t.hol.continuous t.sub ℤ).H a := by
  rw [inspect, DG.Hom.comp_apply, Sheaf.edgeΓ_apply,
    ← DG.Hom.comp_apply ((L h.cm ℤ).eval y).H, ← DG.Hom.H_comp]
  exact scan_lip_H h.cm t.hol.continuous t.sub t.comm a

lemma inspect_bijective : Bijective (h.inspect.slice (2*(c:ℤ))) := by
  have := C.metrizableSpace
  have u := L_flabby (M := ℤ) h.cm h.closed
  have v := h.local_GE (M := ℤ)
  have e : Bijective ((L h.cm ℤ).edgeΓ.slice (2*(c:ℤ))) :=
    Sheaf.Cohort.opens.edgeΓ (fun _ _ => u.deg _) v le_rfl
  exact e.comp ((toL h.cm ℤ).H.bijective_iff_slice.mp
    (DG.Hom.qi_of_bijective _ (toL_bijective h.cm h.closed)) _)

lemma action_bijective {z} (dz : (BettiIn (range i) ℤ).Deg (2*(c:ℤ)) z)
    (hz : ∀ y, Reads (h.inspect z y) 1) (M : Type) [AddCommGroup M] :
    Bijective (fun a =>
      (gActWith (range i) (AddMonoidHom.smul.flip : M →+ ℤ →+ M)).H a z) := by
  have := C.metrizableSpace
  let p := (AddMonoidHom.smul.flip : M →+ ℤ →+ M)
  have q := sheaf_right (action h.cm p)
    (S_flabby h.cm h.closed.isInducing) (L_flabby h.cm h.closed)
    ((toL h.cm ℤ).H.deg₀ dz) (fun y => h.local_action (hz y) M)
  apply ((DG.Hom.qi_of_bijective _ (toL_bijective (M := M) h.cm h.closed)).bijective.of_comp_iff' _).mp
  refine Eq.mpr (congrArg Bijective ?_) (q.comp
    (DG.Hom.qi_of_bijective _ (toS_bijective h.cm h.closed.isInducing)).bijective)
  exact funext fun a => (action_Γ_H h.cm p a z).symm

omit [OpenLC Y] in
theorem purity_support_impl :
    ∃ z : BettiIn (range i) ℤ,
      (∀ z', z' = z ↔
        (BettiIn (range i) ℤ).Deg (2*(c:ℤ)) z' ∧
        ∀ {Z : Type} [TopologicalSpace Z] {D : Scene Z}
          {q : Z → X} {x : Z} {y : Y} (t : h.Probe D q x y),
          (kPullIn t.hol.continuous t.sub ℤ).H z' = D.orientation.point x (1:ℤ)) ∧
      ∀ (M : Type) [AddCommGroup M],
        Bijective (fun a =>
          (gActWith (range i) (AddMonoidHom.smul.flip : M →+ ℤ →+ M)).H a z) := by
  have := E.openLC
  obtain ⟨s,hs⟩ := h.local_section (1:ℤ)
  have ds := (Sheaf.Γ.deg_iff s).mpr fun _ => h.local_deg _
  obtain ⟨⟨z,dz⟩,e⟩ := h.inspect_bijective.surjective ⟨s,ds⟩
  have hz (y) : Reads (h.inspect z y) 1 := by
    rw [show h.inspect z = s from congrArg Subtype.val e]; exact hs y
  refine ⟨z, fun z' => ⟨?_,?_⟩, h.action_bijective dz hz⟩
  · rintro rfl
    refine ⟨dz,fun t => ?_⟩
    rw [← inspect_readout]
    exact hz _ t
  · rintro ⟨d,g⟩
    refine congrArg Subtype.val (h.inspect_bijective.injective (a₁ := ⟨_,d⟩) (a₂ := ⟨_,dz⟩)
      ( Subtype.ext (Sheaf.Γ.ext fun y => Reads.ext ?_ (hz y))))
    intro Z _ D q x t
    change t.readout ℤ (h.inspect z' y) = _
    rw [inspect_readout]
    exact g t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim
