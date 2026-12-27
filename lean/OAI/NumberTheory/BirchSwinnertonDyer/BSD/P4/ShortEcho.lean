module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Copies
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Drape

/-!
# Vertex echoes

We do slot calculations at a single plot into the quotient for a fixed
final top block. This can involve many copies (tensor with copies;
sensors evaluate lengths multiplied accordingly). An Echo records an
exact functor, a criterion to vanish on objects of sufficiently small
length, and an operation on rigs preserving liftability.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Horizon
open P2 Log

variable {α β I J K : Type} {b : Budget α}
    {R : Realization} [R.World] {H : Horizon.{u,v} R}
    {B : α → AxBlock ℝ I} {x y : Seen R b B} {f g : x ⟶ y}

lemma Close.rfl : H.Close f f :=
  fun _ => Filter.Eventually.of_forall fun _ => Eq.refl _

lemma Close.pull (hf : H.Close f g) (b' : Budget β) (q : β → α) :
    H.Close ((Seen.pull b' q).map f) ((Seen.pull b' q).map g) :=
  fun i => hf (q i)

lemma Close.tensor
    {B' : α → AxBlock ℝ J} {x' y' : Seen R b B'} {f' g' : x' ⟶ y'}
    {D : α → AxBlock ℝ K} (fork : ∀ i, Forked (B i).s (B' i).s (D i).s)
    (hf : H.Close f g) (hf' : H.Close f' g') :
    H.Close ((Seen.tensor fork).map f f') ((Seen.tensor fork).map g g') := by
  intro i
  filter_upwards [hf i, hf' i] with p h h'
  let s : Sonde R b D := ⟨i,p.1,p.2⟩
  exact congrArg₂ (s.tensor fork).day.map h h'

end BSD.P4.Horizon

namespace BSD.P4.Short
open P2 Log

variable {α K I J : Type}
variable {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {b : Budget α}
variable {T : α × ℕ → AxBlock ℝ K} {A : α × ℕ → AxBlock ℝ I}

/-- Length bound after repetitions. -/
def Tiny (n : α × ℕ → ℕ) (x : Seen R b.bump A) : Prop :=
  ∃ z, b.error.Small z ∧ ∀ s : Sonde R b.bump A,
    (n s.i : ENNReal) * s.sense.len (x s) ≤ z s.i

variable (Φ b T A) in
structure Echo (n : α × ℕ → ℕ) where
  F : Seen R b.bump A ⥤ Φ.Dias b
  left : PreservesFiniteLimits F
  right : PreservesFiniteColimits F
  zero : ∀ {x}, Tiny n x → IsZero (F.obj x)
  rig {x} : Rig (saw R b.bump A) x → Rig (Φ.via b T) (F.obj x)
  lift {x y} {u : Rig _ x} {v : Rig _ y} {f} :
    u.Lift v f → (rig u).Lift (rig v) (F.map f)
  can {x y} {u : Rig _ x} {v : Rig _ y} {f} :
    Φ.Can u v f → (rig u).Lift (rig v) (F.map f)
  close {x y} {f g : x ⟶ y} : Φ.Close f g → F.map f = F.map g

namespace Echo

variable {n : α × ℕ → ℕ} (e : Echo Φ b T A n)

attribute [instance] left right

instance : e.F.Additive := Functor.additive_of_preserves_binary_products _

variable {x y : Seen R b.bump A}
    {u : Rig (saw R b.bump A) x} {v : Rig (saw R b.bump A) y} {f : x ⟶ y}

lemma liso {g} (h : u.LIso v g) :
    (e.rig u).LIso (e.rig v) (e.F.mapIso g) :=
  ⟨e.lift h.hom,e.lift h.inv⟩

lemma lsm (h : u.LSM v f) :
    (e.rig u).LSM (e.rig v) (e.F.map f) :=
  let ⟨_, k, l⟩ := h.exists_ret
  ⟨e.lift h.lift, _, e.lift k, by rw [← Functor.map_comp,l,e.F.map_id]⟩

lemma lse (h : u.LSE v f) :
    (e.rig u).LSE (e.rig v) (e.F.map f) :=
  let ⟨_, k, l⟩ := h.exists_sec
  ⟨e.lift h.lift, _, e.lift k, by rw [← Functor.map_comp,l,e.F.map_id]⟩


lemma haze_zero (h : Tiny (fun _ => 1) x) : IsZero ((Φ.haze b A).obj x) := by
  obtain ⟨_, hs, h⟩ := h
  refine (Φ.size.isZero_iff b.error ((Φ.scrub b.bump A).obj x)).mpr
    (hs.of_le fun i => iSup_le fun d =>
      (Φ.len_le d _).trans (iSup_le fun p => ?_))
  let s : Sonde R b.bump A := ⟨i,p.1,p.2⟩
  specialize h s
  rw [Nat.cast_one,one_mul] at h
  exact h

def root : Echo Φ b T T (fun _ => 1) where
  F := Φ.haze b T
  left := inferInstance
  right := inferInstance
  zero := haze_zero
  rig := Φ.hazy
  lift := Φ.lift
  can := Φ.can
  close h := congrArg (Φ.fogQ b).map (Φ.close h)


variable {L : Type} {B : α × ℕ → AxBlock ℝ J} {C : α × ℕ → AxBlock ℝ L}
    {m : α × ℕ → ℕ}
    (fork : ∀ i, Forked (A i).s (B i).s (C i).s)
    {z : Seen R b.bump B}

lemma tensor_tiny (hx : Copies m x) (h : Tiny (fun i => n i * m i) z) :
    Tiny n ((Seen.tensor fork).obj x z) := by
  obtain ⟨_, hs,h⟩ := h
  refine ⟨_,hs,fun s => ?_⟩
  rw [hx.len,← mul_assoc, ← Nat.cast_mul]
  exact h _


def repeatLeft (e : Echo Φ b T C n) (hu : u.Represented) (hx : Copies m x) :
    Echo Φ b T B (fun i => n i * m i) where
  F := (Seen.tensor fork).left x ⋙ e.F
  left := by have := (Seen.left_exact fork hu.sense).1; infer_instance
  right := by have := (Seen.left_exact fork hu.sense).2; infer_instance
  zero h := e.zero (tensor_tiny fork hx h)
  rig v := e.rig (u.times fork v)
  lift h := e.lift (u.lift_id.tensor (tensorSquare fork) h)
  can h := e.can (Φ.can_left fork hu h)
  close h := e.close (Horizon.Close.rfl.tensor fork h)

end Echo
end BSD.P4.Short

/-!
# Readings on the visible level

For visible objects, a paint gives a reading to some visible shade with
a rig. All this will pass through Echo to give lenses in the mist.
-/

namespace BSD.P4.Short
open P2 Log

variable {α K I : Type}
variable {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {b : Budget α}
variable {A : α → AxBlock ℝ I}
variable {x y z : Seen R b A}

structure Paint (x : Seen R b A) where
  shade : Seen R b A
  read : x ⟶ shade
  rig : Rig (saw R b A) shade


namespace Paint

def pure (u : Rig (saw R b A) x) : Paint x :=
  ⟨_,𝟙 _,u⟩

def Reads (p : Paint x) (q : Paint y) (f : x ⟶ y) : Prop :=
  ∃ g, p.rig.Lift q.rig g ∧ p.read ≫ g = f ≫ q.read

def Clear (p : Paint x) (q : Paint y) (f : x ⟶ y) : Prop :=
  ∃ g, p.rig.LSM q.rig g ∧ p.read ≫ g = f ≫ q.read

variable {p : Paint x} {q : Paint y} {r : Paint z} {f : x ⟶ y} {g : y ⟶ z}

lemma Clear.reads (h : p.Clear q f) : p.Reads q f :=
  let ⟨_,h,e⟩ := h
  ⟨_,h.lift,e⟩

lemma clear_id (p : Paint x) : p.Clear p (𝟙 _) :=
  ⟨_, p.rig.lIso_refl.lsm, by simp⟩


lemma reads_id (p : Paint x) : p.Reads p (𝟙 _) := p.clear_id.reads

section product

variable {J L : Type} {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ L}
    (fork : ∀ i, Forked (A i).s (B i).s (C i).s)
    {x' y' : Seen R b B} {p' : Paint x'} {q' : Paint y'} {f' : x' ⟶ y'}

def times (p : Paint x) (p' : Paint x') :
    Paint ((Seen.tensor fork).obj x x') where
  shade := (Seen.tensor fork).obj p.shade p'.shade
  read := (Seen.tensor fork).map p.read p'.read
  rig := p.rig.times fork p'.rig



lemma Reads.comp (hf : p.Reads q f) (hg : q.Reads r g) : p.Reads r (f ≫ g) :=
  let ⟨_,h,c⟩ := hf
  let ⟨_,k,d⟩ := hg
  ⟨_, h.comp k, by rw [← Category.assoc,c,Category.assoc,d,Category.assoc]⟩

lemma Reads.times (hf : p.Reads q f) (hf' : p'.Reads q' f') :
    (p.times fork p').Reads (q.times fork q') ((Seen.tensor fork).map f f') :=
  let ⟨_,h,c⟩ := hf
  let ⟨_,k,d⟩ := hf'
  ⟨_, h.tensor (tensorSquare fork) k, by
    change (Seen.tensor fork).map _ _ ≫ _ = _ ≫ (Seen.tensor fork).map _ _
    rw [← SharedCat.BiAdd.map_comp,c,d,SharedCat.BiAdd.map_comp]⟩

lemma Clear.comp (hf : p.Clear q f) (hg : q.Clear r g) : p.Clear r (f ≫ g) :=
  let ⟨_,h,c⟩ := hf
  let ⟨_,k,d⟩ := hg
  ⟨_, h.comp k, by rw [← Category.assoc,c,Category.assoc,d,Category.assoc]⟩

lemma Clear.times (hf : p.Clear q f) (hf' : p'.Clear q' f') :
    (p.times fork p').Clear (q.times fork q') ((Seen.tensor fork).map f f') :=
  let ⟨_,h,c⟩ := hf
  let ⟨_,k,d⟩ := hf'
  ⟨_, h.tensor (tensorSquare fork) k, by
    change (Seen.tensor fork).map _ _ ≫ _ = _ ≫ (Seen.tensor fork).map _ _
    rw [← SharedCat.BiAdd.map_comp,c,d,SharedCat.BiAdd.map_comp]⟩


def Bright (p : Paint x) (q : Paint y) (e : x ≅ y) : Prop :=
  ∃ g, p.rig.LIso q.rig g ∧ p.read ≫ g.hom = e.hom ≫ q.read

variable {e : x ≅ y}

lemma Bright.clear (h : p.Bright q e) : p.Clear q e.hom :=
  let ⟨_,k,c⟩ := h
  ⟨_,k.lsm,c⟩

lemma bright_refl (p : Paint x) : p.Bright p (.refl _) :=
  ⟨_,p.rig.lIso_refl,by simp⟩

lemma Bright.symm (h : p.Bright q e) : q.Bright p e.symm :=
  let ⟨_,k,c⟩ := h
  ⟨_, k.symm, by rw [← cancel_epi e.hom, ← Category.assoc, ← c]; simp⟩

lemma Bright.trans {e'} (h : p.Bright q e) (k : q.Bright r e') :
    p.Bright r (e ≪≫ e') :=
  let ⟨_,h,c⟩ := h
  let ⟨_,k,d⟩ := k
  ⟨_, h.trans k, by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,c,Category.assoc,d,Category.assoc]⟩

lemma Bright.times {e'} (hf : p.Bright q e) (hf' : p'.Bright q' e') :
    (p.times fork p').Bright (q.times fork q') ((Seen.tensor fork).iso e e') :=
  let ⟨_,h,c⟩ := hf
  let ⟨_,k,d⟩ := hf'
  ⟨_, h.tensor (tensorSquare fork) k, by
    simp only [Paint.times, SharedCat.BiAdd.iso_hom]
    rw [← SharedCat.BiAdd.map_comp,c,d,SharedCat.BiAdd.map_comp]⟩


def unit : Paint (Seen.unit R b A) :=
  pure (Rig.unit ..)

variable (inc : ∀ i, (B i).s ⊆ (C i).s)

def grow (p' : Paint x') :
    Paint ((Seen.grow (c:=b) id inc).obj x') where
  shade := (Seen.grow id inc).obj p'.shade
  read := (Seen.grow id inc).map p'.read
  rig := p'.rig.push (growSquare id (.refl b) inc)


lemma lunit (hp' : p'.rig.Represented) :
    (unit.times fork p').Bright (p'.grow (fun i => (fork i).right))
      ((Seen.lunit fork).app x') :=
  ⟨_,Rig.lIso_lunit fork hp',(Seen.lunit fork).hom.naturality p'.read⟩

variable {I' J' L' : Type} {D : α → AxBlock ℝ I'}
    {E : α → AxBlock ℝ J'} {G : α → AxBlock ℝ L'}
variable (ab : ∀ i, Forked (A i).s (B i).s (D i).s)
  (bc : ∀ i, Forked (B i).s (C i).s (E i).s)
  (dc : ∀ i, Forked (D i).s (C i).s (G i).s)
  (ae : ∀ i, Forked (A i).s (E i).s (G i).s)

lemma assoc {z : Seen R b C} {r : Paint z}
    (hp : p.rig.Represented) (hp' : p'.rig.Represented) (hr : r.rig.Represented) :
    ((p.times ab p').times dc r).Bright (p.times ae (p'.times bc r))
      ((Seen.assoc ab bc dc ae).app x x' z) :=
  ⟨_,Rig.lIso_assoc ab bc dc ae hp hp' hr,
    (Seen.assoc ab bc dc ae).naturality p.read p'.read r.read⟩

end product
end Paint


namespace Echo

variable {T : α × ℕ → AxBlock ℝ K} {A : α × ℕ → AxBlock ℝ I}
    {n : α × ℕ → ℕ} (e : Echo Φ b T A n)
    {x y : Seen R b.bump A} {p : Paint x} {q : Paint y} {f : x ⟶ y}

def Sharp (p : Paint x) (q : Paint y) (f : x ⟶ y) : Prop :=
  ∃ g, (e.rig p.rig).LSM (e.rig q.rig) (e.F.map g) ∧ p.read ≫ g = f ≫ q.read

def Reads (p : Paint x) (q : Paint y) (f : x ⟶ y) : Prop :=
  ∃ g, (e.rig p.rig).Lift (e.rig q.rig) (e.F.map g) ∧ p.read ≫ g = f ≫ q.read

lemma sharp (h : p.Clear q f) : e.Sharp p q f :=
  let ⟨_,h,c⟩ := h
  ⟨_,e.lsm h,c⟩

lemma reads (h : p.Reads q f) : e.Reads p q f :=
  let ⟨_,h,c⟩ := h
  ⟨_,e.lift h,c⟩

end Echo
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
