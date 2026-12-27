module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Trip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.OpsPorts

/-!
# Comparing operations on an arch sticker

On the track plus arch pin one can test a competitor by matrices
on track labels. Competitors may use (1) globals, (2) the track
itself, (3) arch operations at either endpoint.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat BSD.Bound Log

variable {α β I : Type} {b : Budget α}

open Short

namespace Track

variable (t : Track b I)

def zone (i : α) := WKey.InArchEdge t.ends t.x t.y (t.e.atIndex i)
def labels (i : α) := (t.gate.key i).Labels

lemma zone_glob (i) : t.zone i .glob := .inl (.inl rfl)
lemma zone_arch {v} (hv : v ∈ t.ends) (i s) :
    t.zone i (.pin v (.infinite ratInf) s) :=
  .inl (.inr ⟨v,hv,s,rfl⟩)
lemma zone_gate (i) : t.zone i (t.gate.key i) := .inr (.inl rfl)

end Track

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}

namespace Track

variable (t : Track b I) {u v : I} (hv : v ∈ t.ends) (s : Span b)
variable (S : Station R B (.ord b I))

lemma restr :
    S.Restr t.cuts (t.marked v s) :=
  S.restr (List.subset_cons_of_subset _ (List.Subset.refl _))

lemma restr_arch :
    S.Restr [arch v s] (t.marked v s) :=
  S.restr (by simp [marked])

private lemma listens {k : Gate b I}
    (h : S.Restr (k.cuts (.ord b I)) (t.marked v s)) (j : Sonde R b B) :
    j.sense.Listens (j.cuts (.ord b I) (t.marked v s)) (k.key j.i) := by
  have hr := h j
  rw [j.cuts_gate] at hr
  exact hr.listens

include hv

lemma restr_guard (hu : u ∈ t.ends) :
    ∃ d : Span b, S.Restr [arch u d] (t.marked v s) := by
  obtain ⟨d,h⟩ := t.guard hv s hu
  refine ⟨d,fun j => (j.sense.restr_iff).mpr (fun q hq => ?_)⟩
  simp [Sonde.cuts] at hq
  subst q
  exact h.killed j

include S in
private lemma acc (j : Sonde R b B) :
    j.sense.Accurate (t.zone j.i) (j.cuts (.ord b I) (t.marked v s)) (t.labels j.i) := by
  apply j.sense.accurate_arch_edge _
    (t.listens s S (k := t.gate) (t.restr s S) j) t.x_mem t.y_mem (t.wf.key _)
  intro u hu
  obtain ⟨d,h⟩ := t.restr_guard hv s S hu
  exact t.listens s S (k := .arch u d) h j

variable {x y : α → Wrd I} {f g : ∀ i, WOp (x i) (y i)}
variable {d : OTb b I}

lemma marked_replace
    (hf : S.Has (t.marked v s) d f) (hg : S.Pledge (t.marked v s) d g)
    (kf : ∀ i, ∀ k ∈ (f i).keys, t.zone i k)
    (kg : ∀ i, ∀ k ∈ (g i).keys, t.zone i k)
    (he : ∀ i p l, t.labels i l → (f i).mat p l = (g i).mat p l) :
    S.Has (t.marked v s) d g := by
  refine ⟨hg.src,hg.tgt,hg.cost,hg.admits,S.eval _ _ f,fun j => ?_⟩
  exact (hf.shows j (kf j.i)).rel_eval (t.acc hv s S j) (hg.cost _) (hg.admits j).heard
    (kg j.i) (fun l hl => by rw [WOp.testMat,WOp.testMat,he _ _ _ hl])

end Track

namespace Trip

/-- Op with its fee available after marking. -/
abbrev Tagged (t : Trip b I) (M : Model R) (B : α → AxBlock ℝ I) (w : α → Wrd I)
    (v : I) (s : Span b) :=
  (M.station b B).Has (t.marked v s) t.fee (t.opW w)

variable (t : Trip b I) {w : α → Wrd I}

omit [Finite I] [LinearOrder I] in
lemma op_zone (i) : ∀ k ∈ (t.opW w i).keys, t.zone i k := by
  simpa [opW, op, WOp.keys_tranSign_plus, Track.gate] using t.zone_gate i

variable {v : I} (hv : v ∈ t.ends) (s : Span b)
include hv

lemma tagged (h : Load M b B w)
    {f : ∀ i, WOp (t.srcW w i) (t.tgtW w i)}
    (hf : (M.station b B).Has (t.marked v s) t.fee f)
    (kf : ∀ i, ∀ k ∈ (f i).keys, t.zone i k)
    (he : ∀ i p l, t.labels i l → (f i).mat p l =
      Matrix.kronecker (t.A.obj.act p (l t.x / l t.y)) 1) :
    t.Tagged M B w v s :=
  t.marked_replace hv s _ hf
    ((h.pledge t).res hf.src hf.tgt (t.restr s _))
    kf (t.op_zone) (fun i p l hl => (he i p l hl).trans (mat_opW ..).symm)

end Trip

namespace Track

omit [M.Full] in
lemma marked_res (t : Track b I) {v : I} (hv : v ∈ t.ends) (s : Span b)
    {ps d} {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}
    (hf : (M.station b B).Has ps d f)
    (h : (M.station b B).Restr ps (t.marked v s)) :
    (M.station b B).Has (t.marked v s) d f :=
  hf.res (t.marked_slot hv s hf.src.valid) (t.marked_slot hv s hf.tgt.valid) h

end Track

/-! ## Removing background with bleach -/

open scoped Kronecker
namespace Load

section
variable {w : α → Wrd I}

omit [Finite I] [LinearOrder I] [M.Full] in
lemma bleach (h : Load M b B w) (v : I) (c : α → ℝ) :
    Load M b B (fun i => (w i).bleach v (c i)) :=
  ⟨h.toPermit, h.valid.bleach ..⟩

end

omit [Finite I] [LinearOrder I] in
private lemma tree_eq {s : Shape} (t w : WTree (I × ℝ) s)
    (h : (WW.mk s t : Wrd I) = WW.mk s w) : t = w := by injection h

omit [Finite I] [LinearOrder I] in
private lemma bleach_tree {x : Wrd I} {v : I} {c : ℝ} (h : ¬ x.Hit v c) :
    (x.bleach v c).tree = x.tree :=
  tree_eq _ _ (WW.bleach_self h)

omit [M.Full]

variable {x w : α → Wrd I}
variable (hw : M.Valid b B (fun i => x i * w i)) (v : I) {c}
variable (hc : Lin b.u c) (hx : ∀ i, ¬ (x i).Hit v (c i))
variable (s : Span b) (hs : Slate c s.val)
include hw hc hx hs

lemma bleachOut :
    (M.station b B).Has [arch v s] 0
      (fun i => (WAtom.bleachOut (w i) v (c i) (s.atIndex i)).op.left (x i)) := by
  let t i := ((x i).bleach v (c i)).tree
  have e : t = fun i => (x i).tree := funext fun i => bleach_tree (hx i)
  have h : (M.station b B).Has [arch v s] 0
      (x := fun i => x i * w i)
      (y := fun i => WW.mk (x i).ι (t i) * (w i).bleach v (c i))
      (fun i => .atom ⟨.pin v (.infinite ratInf) (s.atIndex i),[],
        fun p g => (x i * w i).bleachMat v (c i) p ((ArchSector.ofRep g).gal)⟩) :=
    (M.bleachHas b B).bleachOut hw v hc s hs
  rw [e] at h
  simp only [WW.bleachMat_mul, WW.bleachMat_no _ _ _ _ _ (hx _)] at h
  exact h

lemma bleachIn :
    (M.station b B).Has [arch v s] 0
      (fun i => (WAtom.bleachIn (w i) v (c i) (s.atIndex i)).op.left (x i)) := by
  let t i := ((x i).bleach v (c i)).tree
  have e : t = fun i => (x i).tree := funext fun i => bleach_tree (hx i)
  have h : (M.station b B).Has [arch v s] 0
      (y := fun i => x i * w i)
      (x := fun i => WW.mk (x i).ι (t i) * (w i).bleach v (c i))
      (fun i => .atom ⟨.pin v (.infinite ratInf) (s.atIndex i),[],
        fun p g => (x i * w i).bleachMat v (c i) p ((ArchSector.ofRep g).gal⁻¹)⟩) :=
    (M.bleachHas b B).bleachIn hw v hc s hs
  rw [e] at h
  simp only [WW.bleachMat_mul, WW.bleachMat_no _ _ _ _ _ (hx _)] at h
  exact h

end Load

namespace Trip

variable (t : Trip b I) {w : α → Wrd I} (h : Load M b B w)
include h

lemma tagged_bleach {v} (hv : v ∈ t.ends) {c}
    (hc : Lin b.u c) (hx : ∀ i, ¬ (t.src i).Hit v (c i)) (hy : ∀ i, ¬ (t.tgt i).Hit v (c i))
    (j : t.Carries M B (fun i => (w i).bleach v (c i)))
    (s : Span b) (hs : Slate c s.val) :
    t.Tagged M B w v s := by
  have l := t.marked_res hv s (Load.bleachOut (h.srcW t) v hc hx s hs) (t.restr_arch s _)
  have m := t.marked_res hv s j (t.restr s _)
  have r := t.marked_res hv s (Load.bleachIn (h.tgtW t) v hc hy s hs) (t.restr_arch s _)
  apply t.tagged hv s h (((l.comp m).comp r).relax (by simp))
  · intro i k
    simp only [WOp.keys_comp,WOp.keys_left,WAtom.op_eq,WOp.keys_atom,List.mem_append,
      List.mem_singleton,WAtom.bleachOut_key,WAtom.bleachIn_key]
    rintro ((rfl|hk)|rfl)
    · exact t.zone_arch hv ..
    · exact t.op_zone i k hk
    · exact t.zone_arch hv ..
  · intro i p l _
    rw [WOp.mat_comp,WOp.mat_comp,WOp.mat_left,WOp.mat_left,t.mat_opW]

    simp only [Matrix.kronecker, WAtom.op_eq, WOp.mat_atom]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, one_mul]
    rw [WAtom.bleachIn_key, WAtom.bleachOut_key,WAtom.bleachIn_out]

end Trip

/-! ## Direct readout -/

def Track.Hue (t : Track b I) :=
  ∃ g : ℤˣ, ∀ i z, 0 < t.e.val i z → Common.gaussChar z.g = g

omit [Finite I] [LinearOrder I] in
lemma Track.Hue.pull {t : Track b I} (h : t.Hue) (r : β → α) : (t.pull r).Hue :=
  h.imp (fun _ h _ => h _)

namespace Trip

private def signOp (t : Trip b I) (g : ℤˣ) :=
  if g = 1 then 1 else t.A.obj.conj

variable (t : Trip b I)

private abbrev K : Wrd I := .base t.A.obj.ι

private lemma unbetti {S : Type} [Semiring S] {n : Type} [Fintype n] [DecidableEq n]
    {U V F C B : Matrix n n S} (h : U * V = 1) (e : V * F = C * B) :
    U * (C * B) = F := by rw [← e, ← Matrix.mul_assoc, h, one_mul]

omit [Finite I] [LinearOrder I] in
private lemma sign_eq {g : ℤˣ} (hg : ∀ i z, 0 < t.e.val i z → Common.gaussChar z.g = g)
    (s r : Cut ℝ) (i p l) (hl : t.labels i l) :
    (WAtom.bettiIn (t.tgt i) t.x s).mat p (l t.x) *
      ((t.signOp g).castInt _ * (WAtom.bettiOut (t.src i) t.y r).mat p (l t.y)) =
      t.A.obj.act p (l t.x / l t.y) := by
  obtain ⟨a,ha⟩ := hl
  have eq : Common.gaussChar (l t.x / l t.y) = g := by
    let z : TimeAxis := ⟨a, l t.x / l t.y⟩
    have he : l t.x / l t.y = z.g := by rfl
    exact (congrArg Common.gaussChar he).trans (hg i z ha)
  subst g
  exact unbetti (n := t.A.obj.ι)
    (WAtom.bettiIn_out (t.tgt i) t.x s p (l t.x))
    (WAtom.bettiOut_tran t.x t.y s t.A (t.c i) (t.d i)
      (t.e.atIndex i) t.atX (t.P i) p (l t.x) (l t.y) r)

lemma tagged_betti {w} (h : Load M b B w) (hue : t.Hue)
    (s : Span b) (hs : Slate t.c s.val) :
    t.Tagged M B w t.x s := by
  obtain ⟨g,hg⟩ := hue
  obtain ⟨r,hr⟩ := t.restr_guard t.x_mem s (M.station b B) t.y_mem
  have l := Station.Ports.bettiOut (S := M.station b B) (.plus t.A) t.y t.d r
    (h.src t) (by simp)
  have a : M.Valid b B (fun _ => t.K) := .base b h.allows _
  have m := Station.Basic.uniform (S := M.station b B)
    a a (fun _ => t.signOp g) (fun _ => .base ..) (BoxMat.const _)
  have n := (M.shortWorks b B).bettiIn (.plus t.A) t.x (h.tgt t) s hs
  have l' := t.marked_res t.x_mem s (l.has_right h.valid) hr
  have m' := t.marked_res t.x_mem s (m.has_right h.valid) (Station.restr_nil _)
  have n' := t.marked_res t.x_mem s (n.has_right h.valid) (t.restr_arch s _)
  apply t.tagged t.x_mem s h (((l'.comp m').comp n').relax (by simpa using t.fee_nonneg))
  · simp [Track.zone_arch _ t.x_mem, Track.zone_arch _ t.y_mem, Track.zone_glob]
  · simp only [WOp.mat_comp, WOp.mat_right,WAtom.op_eq,WOp.mat_atom]

    intro i p l hl
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,mul_one,mul_one]
    exact congrArg (fun U => U ⊗ₖ (1 : Matrix (w i).ι (w i).ι ℤ_[p]))
      (t.sign_eq hg (s.atIndex i) (r.atIndex i) i p l hl)

end Trip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
