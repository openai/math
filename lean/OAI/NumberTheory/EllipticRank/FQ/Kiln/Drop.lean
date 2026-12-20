module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Ore
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Many
public import OAI.NumberTheory.EllipticRank.FQ.Chute

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

namespace ChuteProof

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many FQ.Zoom.high
open HX.Knobs

variable {z : Input} (r : Zoom z) {a b : z.sig.Wire}

abbrev rise (x : Batch a) : Batch (r.up a) := x

@[legal] theorem legal_rise : Legal (@rise z r) := by legal

theorem ready_rise {x : Batch a} (h : x.Ready) : (rise r x).Ready :=
  Batch.ready _ (show r.scale.Mod x.count by trop [h.count,r.le]) h.depth h.fits

/-- Low-admissible batch gives high zone. -/
abbrev top (x : Batch a) (h : x.Ready) := (rise r x).zone (ready_rise r h)

@[legal] theorem legal_top : Legal (@top z r) := by legal

abbrev sink (s : Stamp (r.up a)) : Stamp a := s

@[legal] theorem legal_sink : Legal (@sink z r) := by legal

/-- Conversely, high stamp here always low-admissible. -/
theorem ready_sink {s : Stamp (r.up a)} (h : s.Ready) : (sink r s).Ready :=
  Stamp.ready _ (Batch.Ready.fits (x:=s.batch) h) (Batch.Ready.depth (x:=s.batch) h)

theorem present {P : Obj} [Testable P] {a : P → z.sig.Wire} (ha : Legal a)
    {U : ∀ i, (C r.high).Zone (r.up (a i))} (hu : Legal U) :
    ∃ (x : ∀ i, Batch (a i)) (h : ∀ i, (x i).Ready), Legal x ∧ U = fun i => top r (x i) (h i) := by
  obtain ⟨s,h,k,rfl⟩ := present_stamp (by legal) hu
  exact ⟨_,fun i => ready_sink r (h i),by legal,rfl⟩

theorem exists_top (U : (C r.high).Zone (r.up a)) :
    ∃ (x : Batch a) (h : x.Ready), U = top r x h := by
  obtain ⟨s,h,rfl⟩ := rep_stamp U
  exact ⟨_,ready_sink r h,rfl⟩

private theorem sync {x : z.G.R} {y : r.high.G.R} {w : Oracle.Read}
    (h : Reads r.high Oracle.master w y) (k : Reads z Oracle.master w x) :
    y.val =ₐ[z.G.v] x.val := by
  have le : z.G ≤ r.high.G := r.le
  trop [h.approx,k.approx]

variable {x y : Batch a}

theorem dim_top (h : x.Ready) : (top r x h).dim.val =ₐ[z.G.v] (x.zone h).dim.val :=
  sync r (Batch.dim_reads ..) (Batch.dim_reads ..)

/-- Comparison descends (common readers for lengths of sums). -/
theorem le_top (h : x.Ready) (k : y.Ready) (le : top r x h ≤ top r y k) :
    x.zone h ≤ y.zone k := by
  rw [← sup_dim_test]
  have d : (top r y k ⊔ top r x h).dim.val =ₐ[z.G.v] (y.zone k ⊔ x.zone h).dim.val :=
    sync r (Batch.diff_reads ..) (Batch.diff_reads ..)
  rw [sup_eq_left.mpr le] at d
  rtrop [dim_top r k]

/-- Thus well-defined descent. -/
def drop (U : (C r.high).Zone (r.up a)) : (C z).Zone a :=
  (exists_top r U).choose.zone (exists_top r U).choose_spec.choose

@[simp] theorem drop_top (h : x.Ready) :
    drop r (top r x h) = x.zone h := by
  have e := (exists_top r (top r x h)).choose_spec.choose_spec
  exact le_antisymm (le_top r _ _ e.ge) (le_top r _ _ e.le)

@[legal] theorem legal_drop : Legal (@drop z r) := by
  legal_intro P a ha U hu
  obtain ⟨x,h,k,rfl⟩ := present r (plot_iff_legal.mp ha) (plot_iff_legal.mp hu)
  simp only [drop_top]; legal

theorem onto {P : Probe} {a : P → z.Reg} (ha : Legal a)
    {V : ∀ i, (C z).Zone (a i)} (h : Legal V) :
    ∃ U : ∀ i, (C r.high).Zone (r.up (a i)), Legal U ∧ ∀ i, drop r (U i) = V i := by
  obtain ⟨x,k,l,rfl⟩ := present_batch ha h
  exact ⟨_,by legal, fun _ => drop_top ..⟩

variable (U : (C r.high).Zone (r.up a))

theorem dim_drop : U.dim.val =ₐ[z.G.v] (drop r U).dim.val := by
  obtain ⟨x,h,rfl⟩ := exists_top r U
  rw [drop_top]; exact dim_top r h

theorem ht_drop : (ht U).val =ₐ[z.G.v] (ht (drop r U)).val := by
  obtain ⟨x,h,rfl⟩ := exists_top r U
  rw [drop_top]; exact sync r (Batch.ht_reads ..) (Batch.ht_reads ..)

theorem drop_ingot {x : z.Ore a} (hx : z.Fine x) :
    drop r (ingot (a := r.up a) x) = ingot x := by
  rw [ingot_eq (r.fine_up hx), ingot_eq hx]
  exact drop_top r (stock_ready hx)

theorem drop_bot : drop r (a := a) ⊥ = ⊥ := by
  rw [← Batch.zone_pad, ← Batch.zone_pad]
  exact drop_top r (Batch.pad_ready _)

theorem drop_image (f : z.sig.Arr a b) :
    drop r (U.image (r.upMap f)) = (drop r U).image f := by
  obtain ⟨x,h,rfl⟩ := exists_top r U
  rw [drop_top, top, ← Batch.zone_sortI, ← Batch.zone_sortI]
  exact drop_top r (h.sortI f)

theorem drop_ker (f : z.sig.Arr a b) :
    drop r (U.ker (r.upMap f)) = (drop r U).ker f := by
  obtain ⟨x,h,rfl⟩ := exists_top r U
  rw [drop_top, top, ← Batch.zone_sortK, ← Batch.zone_sortK]
  exact drop_top r (h.sortK f)

theorem drop_prod (V : (C r.high).Zone (r.up b)) :
    drop r (a := prod a b) (U.prod V) = (drop r U).prod (drop r V) := by
  obtain ⟨x,h,rfl⟩ := exists_top r U
  obtain ⟨y,k,rfl⟩ := exists_top r V
  rw [drop_top, drop_top, top, top, ← Batch.zone_pair, ← Batch.zone_pair]
  exact drop_top r (h.pair k)

variable (V : (C r.high).Zone (r.up a))

theorem drop_sup : drop r (U ⊔ V) = drop r U ⊔ drop r V := by
  change drop r ((U.prod V).image (r.upMap (add a))) = _
  erw [drop_image (a:=prod a a),drop_prod]; rfl

theorem drop_inf : drop r (U ⊓ V) = drop r U ⊓ drop r V := by
  change drop r (((U.prod V).ker (r.upMap (sub a))).image (r.upMap (fst a a))) = _
  erw [drop_image (a:=prod a a),drop_ker (a:=prod a a),drop_prod]; rfl

theorem drop_pi {I : NSA.Obj.{0}} [z.G.Small I] {a : I → z.sig.Wire} (ha : Legal a)
    {U : ∀ i, (C r.high).Zone (r.up (a i))} (hU : Legal U) :
    drop r ((HX.Zone.pi U).image (r.fold a)) = HX.Zone.pi (fun i => drop r (U i)) := by
  obtain ⟨x,h,k,rfl⟩ := present r ha hU
  let y := fun i => rise r (x i)
  have p : (Batch.many y).Project (rise r (Batch.many x)) (r.fold a) := by
    unfold y
    obtain ⟨w,t,rfl⟩ := z.unpack ha
    obtain ⟨x,c,rfl⟩ := k.sections
    std_named [e := r.many_val ha]
    cases e; simp
    exact Ctx.Project.refl _
  have a' : Legal (fun i => r.up (a i)) := by legal
  have k' : Legal y := by unfold y; legal
  simp only [drop_top]
  unfold top Batch.zone
  rw [← Batch.sale_many a' k' _ (fun i => ready_rise r (h i)), p.image,
    ← Batch.sale_many ha k _ h]
  exact drop_top r (Batch.many_ready ha k h)
