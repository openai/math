module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Writes

/-!
# Operator agreement and assembly on detecting families

In the archimedean label construction we will often determine
an operator on an edge by prescribing its value after restriction
to suitably-marked slots, and then proving existence of common
lifts of the predicted values on some generators.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {K L : Set D} {d e r : D}

namespace Op

variable {f g : Op F G K r} {x : F.A} {y z : G.A}

theorem Writes.shrink {a b c : D} (p : f.Writes d e x y) (ma : a ≤ d) (mb : b ≤ e)
    (mc : e ≤ b+c) (hm : G.Monic K c) (hr : a+r ≤ b)
    (hx : x ∈ (F.w a).space) (hy : y ∈ (G.w b).space) : f.Writes a b x y := by
  refine ⟨hr,hx,hy,hm.inj_of mb mc ?_⟩
  rw [post_apply, ← pre_apply f ma p.fits, up_rf]
  exact p.eqn

theorem Writes.by_den (p : f.Writes d e x y) (hz : z ∈ (G.w e).space) :
    f.Writes d e x z ↔ y-z ∈ (G.den K e).space := by
  change _ ↔ ((⟨y,p.tgt⟩ - ⟨z,hz⟩ : (G.w e).space).val ∈ _)
  rw [← G.rf_zero, map_sub, sub_eq_zero, ← p.eqn]
  exact ⟨fun h => h.eqn, fun h => ⟨p.fits,p.src,hz,h⟩⟩

theorem ext_writes_paired {v : D → D} (hv : ∀ d, v d = d+r)
    (h : ∀ d x, x ∈ (F.w d).space →
      ∃ y, f.Writes d (v d) x y ∧ g.Writes d (v d) x y) :
    f = g := by
  apply ext_rf; intro d e k x
  obtain ⟨y,p,q⟩ := h d x x.2
  have u := (hv d).le.trans k
  exact (p.post u).eqn.trans (q.post u).eqn.symm

end Op

/-- Every slot element can be detected after restriction to one slot in a family. -/
def Spots (G : Fabric R D) (K : Set D) (P : Set D → Prop) : Prop :=
  ∀ (d) (x : G.slot K d), (∀ L, P L → ∀ i : G.Covers K L, (i.map d).f x = 0) → x = 0

namespace Spots

variable {P : Set D → Prop}

omit [IsOrderedAddMonoid D] in
theorem den (h : G.Spots K P) {y : G.A} (hy : y ∈ (G.w d).space)
    (t : ∀ L, P L → G.Covers K L → y ∈ (G.den L d).space) : y ∈ (G.den K d).space := by
  apply (G.rf_zero K d ⟨y,hy⟩).mp
  apply h; intro L hL i
  rw [Covers.map_rf, G.rf_zero]; exact t L hL i

variable {f g : Op F G K r}

theorem writes (h : G.Spots K P) {x : F.A} {y : G.A} (hr : d+r ≤ e)
    (hx : x ∈ (F.w d).space) (hy : y ∈ (G.w e).space)
    (t : ∀ L, P L → ∀ i : G.Covers K L, (f.restrict i).Writes d e x y) :
    f.Writes d e x y := by
  refine ⟨hr,hx,hy,sub_eq_zero.mp (h _ _ fun L k i => ?_)⟩
  rw [map_sub, Covers.map_rf, sub_eq_zero, ← Op.restrict_rf_apply]
  exact (t L k i).eqn

theorem op (h : G.Spots K P)
    (t : ∀ L, P L → ∀ i : G.Covers K L, f.restrict i = g.restrict i) :
    f = g := by
  refine Op.ext_rf fun d e k x => sub_eq_zero.mp (h _ _ fun L p i => ?_)
  rw [map_sub, sub_eq_zero, ← Op.restrict_rf_apply, ← Op.restrict_rf_apply, t L p]

end Spots

namespace Op

/-- A collection of operators at a family of slots. -/
structure Album (F G : Fabric R D) (r : D) where
  has : ∀ {L}, Op F G L r → Prop

namespace Album
variable (A : Album F G r)

def seen (L : Set D) : Prop := ∃ f : Op F G L r, A.has f

structure Entry (d : D) (x : F.A) (y : G.A) : Prop where
  src : x ∈ (F.w d).space
  tgt : y ∈ (G.w (d+r)).space
  writes ⦃L : Set D⦄ ⦃f : Op F G L r⦄ : A.has f → f.Writes d (d+r) x y

def story : Story F G (·+r) where
  reads := A.Entry
  src := Entry.src
  tgt := Entry.tgt
  post p h :=
    ⟨F.mono h p.src, G.mono (add_le_add_left h _) p.tgt,
      fun _ _ i => (p.writes i).inc h (add_le_add_left h _) le_rfl⟩
  zero _ := ⟨zero_mem _,zero_mem _,fun _ _ _ => .zero _ le_rfl⟩
  add p q :=
    ⟨add_mem p.src q.src, add_mem p.tgt q.tgt, fun _ _ i => (p.writes i).add (q.writes i)⟩
  smul k p :=
    ⟨Submodule.smul_mem _ _ p.src, Submodule.smul_mem _ _ p.tgt,
      fun _ _ i => (p.writes i).smul k⟩
  diff p := ⟨(F.w _).d_mem p.src,(G.w _).d_mem p.tgt,fun _ _ i => (p.writes i).diff⟩
  grade k p := ⟨(F.w _).p_mem k p.src,(G.w _).p_mem k p.tgt,fun _ _ i => (p.writes i).grade k⟩

def Achieves (f : Op F G K r) : Prop :=
  ∀ ⦃L⦄ ⦃g : Op F G L r⦄, A.has g → ∀ i : G.Covers K L, f.restrict i = g

theorem exists_achieves (spots : G.Spots K A.seen) (h : A.story.Full) :
    ∃ f : Op F G K r, A.Achieves f := by
  have ex : A.story.Exact K := by
    intro d y p
    change Entry A _ _ _ at p
    apply spots.den p.tgt
    rintro L ⟨g,hg⟩ _
    exact (p.writes hg).at_zero
  obtain ⟨f,hf⟩ := A.story.realize (fun _ => rfl) h ex
  refine ⟨f,fun L g hg i => ext_writes_paired (v := (·+r)) (fun _ => rfl) fun d x hx => ?_⟩
  obtain ⟨y,p⟩ := h d hx
  exact ⟨y,(hf p).restrict i, Entry.writes p hg⟩

end Album

/-- Common-value locus in the ambient space. Used for proving operator
identities on a convenient generating set. -/
def agree (f g : Op F G K r) (d : D) : Submodule R F.A where
  carrier := {x | ∃ y, f.Writes d (d+r) x y ∧ g.Writes d (d+r) x y}
  zero_mem' := ⟨_,.zero _ le_rfl,.zero _ le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨_,p,q⟩ ⟨_,p',q'⟩; exact ⟨_,p.add p',q.add q'⟩
  smul_mem' := by
    rintro a _ ⟨_,p,q⟩; exact ⟨_,p.smul a,q.smul a⟩

variable {f g : Op F G K r}

theorem mono_agree (f g : Op F G K r) : Monotone (agree f g) := by
  rintro a b h _ ⟨_,p,q⟩
  exact ⟨_,p.inc h (add_le_add_left h _) le_rfl,q.inc h (add_le_add_left h _) le_rfl⟩

theorem eq_of_agree (h : ∀ d, (F.w d).space ≤ agree f g d) : f = g :=
  ext_writes_paired (v := (·+r)) (fun _ => rfl) (fun d _ hx => h d hx)

/-- Checking agreement after raising at a monic cut detects agreement before. -/
theorem agree_of_raise {e c : D} (hm : G.Monic K c)
    (h : d ≤ e) (k : e ≤ d+c)
    {x : F.A} (hx : x ∈ (F.w d).space) (u : x ∈ agree f g e) :
    x ∈ agree f g d := by
  obtain ⟨z,p,q⟩ := u
  obtain ⟨y,w⟩ := Writes.exists_of f le_rfl hx
  have h' := add_le_add_left h r
  have k' : e+r ≤ d+r+c := (add_le_add_left k r).trans (add_right_comm ..).le
  let w' := w.inc h h' le_rfl
  have q' := (q.by_den w'.tgt).mpr ((p.by_den w'.tgt).mp w')
  exact ⟨_,w,q'.shrink h h' k' hm le_rfl hx w.tgt⟩

end Op

namespace Spots

omit [IsOrderedAddMonoid D]
variable {P Q : Set D → Prop}

theorem trans (h : G.Spots K P)
    (q : ∀ L, P L → G.Covers K L → G.Spots L Q) : G.Spots K Q := by
  intro d x hx
  apply h
  intro L p i
  apply q L p i
  intro M qm j
  rw [Covers.map_trans]
  exact hx M qm _

theorem of_cover (h : P L) (i : G.Covers K L) (j : G.Covers L K) : G.Spots K P := by
  intro d x hx
  have e := congrArg (j.map d).f (hx L h i)
  rwa [Covers.map_trans, Covers.map_self, map_zero] at e

end Spots
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
