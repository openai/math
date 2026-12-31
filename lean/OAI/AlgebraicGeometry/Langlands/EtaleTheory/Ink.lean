module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Stencil
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Twist
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomProduct

/-!
# Root-of-unity stamps
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {X Z Y W : Spc}

/-- Ink: a degree-two cocycle with the support and lifting property. -/
structure Ink (i : Z ⟶ X) (n : ℕ) [NeZero n] where
  inv : InvertibleOn X n
  z : (Mu X n).R.cycles 2
  stencil : Sh.Stencil i z

lemma Sh.Hom.squareGamma {i : Z ⟶ X} {j : W ⟶ Y} {u : Y ⟶ X} {v : W ⟶ Z}
    {S : Site} {A B : Sh S X} (f : A.Hom B) (e : v ≫ i = j ≫ u) (s) :
    B.squareGamma e ((f.pull i).gamma s) =
      ((f.pull u).pull j).gamma (A.squareGamma e s) := by
  exact congrArg (fun g => Sh.Hom.gamma g ((A.pull i).gammaPull v s)) (f.move e)

namespace Ink

variable {i : Z ⟶ X} {n m : ℕ} [NeZero n] [NeZero m] (a : Ink i n)
variable {F G : Sh etale X}

abbrev twist (F : Sh etale X) : Sh etale X := NegTwist a.inv F

abbrev domain (F : Sh etale X) := ((a.twist F).pull i).gammaObj

def map (f : F.Hom G) : a.domain F →+ a.domain G :=
  ((NegTwist.map a.inv f).pull i).gamma

def stamp (F : Sh etale X) : a.domain F →+ F.R.cycles 2 :=
  a.stencil.stamp (NegTwist.pair a.inv F)

def cls (F : Sh etale X) : a.domain F →+ F.H 2 :=
  (F.R.π 2).comp (a.stamp F)

lemma stamp_map (f : F.Hom G) (x) :
    a.stamp G (a.map f x) = f.R.cycles 2 (a.stamp F x) :=
  (a.stencil.map _ (g := (Mu X n).id) (fun _ _ _ => rfl)
    a.stencil (Sh.Stencil.id_cycle a.z) x).symm

lemma cls_map (f : F.Hom G) (x) :
    a.cls G (a.map f x) = f.H 2 (a.cls F x) :=
  congrArg (G.R.π 2) (a.stamp_map f x)

/-- The global pairing test. -/
lemma hit (f : (Mu X n).Hom F) :
    ∃ x, a.cls F x = f.H 2 ((Mu X n).R.π 2 a.z) := by
  let s : (a.twist F).Γ := ⟨f.pt,fun _ _ ht => f.mem ht⟩
  let p := NegTwist.pair a.inv F
  refine ⟨_, congrArg (F.R.π 2) (Subtype.ext
    ((a.stencil.val_stamp p (Sh.Lifts.global s)).trans
      (p.include_left s _ _)))⟩

/-- Comparing with the reduced ink. -/
def pre (b : Ink i m) (d : m ∣ n) (F : Sh etale X) :
    b.domain F →+ a.domain F :=
  ((NegTwist.pre a.inv b.inv F d).pull i).gamma

lemma stamp_pre (b : Ink i m) (d : m ∣ n)
    (e : (Mu.down X d).R.cycles 2 a.z = b.z)
    (F : Sh etale X) (x) :
    a.stamp F (a.pre b d F x) = b.stamp F x :=
  a.stencil.change _ _ _ (Mu.down X d) (fun _ _ _ => rfl) b.stencil e x

lemma cls_pre (b : Ink i m) (d : m ∣ n)
    (e : (Mu.down X d).R.cycles 2 a.z = b.z)
    (F : Sh etale X) (x) :
    a.cls F (a.pre b d F x) = b.cls F x :=
  congrArg (F.R.π 2) (a.stamp_pre b d e F x)

variable {j : W ⟶ Y} {u : Y ⟶ X} {v : W ⟶ Z}

/-- Pullback of marked section. -/
def pull (b : Ink j n) (e : v ≫ i = j ≫ u) (F : Sh etale X) :
    a.domain F →+ b.domain (F.pull u) :=
  (a.twist F).squareGamma e

lemma stamp_pull (b : Ink j n) (e : v ≫ i = j ≫ u)
    (w : ((Mu X n).pullR u).cycles 2 a.z = b.z)
    (F : Sh etale X) (x) :
    (F.pullR u).cycles 2 (a.stamp F x) =
      b.stamp (F.pull u) (a.pull b e F x) := by
  obtain ⟨h,z,s⟩ := b
  change _ = z at w
  subst z
  exact a.stencil.pull (NegTwist.pair a.inv F) e s x

lemma cls_pull (b : Ink j n) (e : v ≫ i = j ≫ u)
    (w : ((Mu X n).pullR u).cycles 2 a.z = b.z)
    (F : Sh etale X) (x) :
    F.pullH u 2 (a.cls F x) =
      b.cls (F.pull u) (a.pull b e F x) :=
  congrArg ((F.pull u).R.π 2) (a.stamp_pull b e w F x)

lemma pull_map (b : Ink j n) (e : v ≫ i = j ≫ u) (f : F.Hom G) (x) :
    a.pull b e G (a.map f x) =
      b.map (f.pull u) (a.pull b e F x) :=
  (NegTwist.map a.inv f).squareGamma ..

lemma pull_pre (b : Ink j n) (c : Ink i m) (k : Ink j m)
    (e : v ≫ i = j ≫ u) (d : m ∣ n) (F : Sh etale X) (x) :
    a.pull b e F (a.pre c d F x) =
      b.pre k d (F.pull u) (c.pull k e F x) :=
  (NegTwist.pre a.inv c.inv F d).squareGamma ..

def evaluate (b : Mu.Basis X n) (F : Sh etale X) :
    a.domain F →+ (F.pull i).gammaObj :=
  ((NegTwist.eval a.inv F b).pull i).gamma

lemma evaluate_map (b : Mu.Basis X n) (f : F.Hom G) (x) :
    a.evaluate b G (a.map f x) = (f.pull i).gamma (a.evaluate b F x) := rfl

lemma evaluate_pre (b : Mu.Basis X n) (c : Ink i m)
    (d : m ∣ n) (F : Sh etale X) (x) :
    a.evaluate b F (a.pre c d F x) = c.evaluate (b.down d) F x := rfl

lemma evaluate_bijective (b : Mu.Basis X n) (hF : F.Killed n) :
    Bijective (a.evaluate b F) :=
  (NegTwist.eval_bijective a.inv F b hF).app i

def Full (F : Sh etale X) : Prop := Surjective (a.cls F)

lemma Full.forward {a : Ink i n} (h : a.Full F) (f : F.Hom G)
    (hf : Surjective (f.H 2)) : a.Full G := by
  intro y
  obtain ⟨y,rfl⟩ := hf y
  obtain ⟨x,rfl⟩ := h y
  exact ⟨_,a.cls_map f x⟩

lemma map_surjective (b : Mu.Basis X n) (f : G.Hom F)
    (hl : Surjective ((f.pull i).gamma)) (k : F.Killed n) (l : G.Killed n) :
    Surjective (a.map f) := by
  intro x
  obtain ⟨z,hz⟩ := hl (a.evaluate b F x)
  obtain ⟨z,rfl⟩ := (a.evaluate_bijective b l).2 z
  exact ⟨z, (a.evaluate_bijective b k).1 ((a.evaluate_map b f z).trans hz)⟩

lemma Full.backward {a : Ink i n} (b : Mu.Basis X n)
    (h : a.Full F) (f : G.Hom F)
    (hf : Injective (f.H 2)) (hl : Surjective ((f.pull i).gamma))
    (k : F.Killed n) (l : G.Killed n) :
    a.Full G := by
  intro y
  obtain ⟨x,hx⟩ := h (f.H 2 y)

  obtain ⟨z,rfl⟩ := a.map_surjective b f hl k l x
  exact ⟨z,hf ((a.cls_map f z).symm.trans hx)⟩

lemma Full.extension {a : Ink i n} (b : Mu.Basis X n)
    {H : Sh etale X} {f : F.Hom G} {g : G.Hom H}
    (s : Sh.SES f g)
    (hl : Surjective ((g.pull i).gamma))
    (k : G.Killed n)
    (l : a.Full F) (r : a.Full H) :
    a.Full G := by
  intro y
  obtain ⟨x,e⟩ := r (g.H 2 y)
  obtain ⟨x,rfl⟩ := a.map_surjective b g hl
    (k.of_surjective (fun p => (s p).surj)) k x
  rw [a.cls_map] at e
  obtain ⟨z,hz⟩ := (s.exact_middle 2 (y-a.cls G x)).mp (by rw [map_sub,e,sub_self])
  obtain ⟨t,rfl⟩ := l z
  exact ⟨a.map f t + x,by rw [map_add,a.cls_map,hz,sub_add_cancel]⟩

end Ink
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
