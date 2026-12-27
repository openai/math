module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face

/-!
# Prefix systems on stars

When stars are inverse limits of their pin prefixes, you get a View
on the formal faces. Factored out of `Exposure`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open CategoryTheory Limits

open P3.Stars P4.Rope

variable {ι : Type} {k : Schedule ι} {P : Config}
variable {t : Track k}
variable {D : Type*} [Category* D]

/-- Read the prefix on a star. -/
structure Beacon (L : Ledger k D) (t : Track k) (X : Test P ⥤ D) where
  span : k.span = 5 * P.T
  read (A n) : X.obj A ⟶ L.star (t.place A n)
  square {A B} (f : A ⟶ B) {m n} (r : L.admits (t.place A m) (t.place B n)) :
    read A m ≫ L.step r = X.map f ≫ read B n
  detect {Z : D} {A} {g h : Z ⟶ X.obj A} :
    (∀ n, g ≫ read A n = h ≫ read A n) → g = h
  realize {Z : D} {A : Test P} (g : ∀ n, Z ⟶ L.star (t.place A n)) :
    (∀ m n (r : L.admits (t.place A m) (t.place A n)), g m ≫ L.step r = g n) →
    ∃ f : Z ⟶ X.obj A, ∀ n, f ≫ read A n = g n

namespace Beacon

variable {L : Ledger k D} {X : Test P ⥤ D}
  (x : Beacon L t X) (G : FaceLimit X)

private lemma projection {I} {S} (a : t.At I S) :
    ∃ p : G.diagram.obj I ⟶ L.star S,
      ∀ (A : Test P) n (h : A.val.face = I) (e : t.place A n = S),
        p = (G.proj A h.ge ≫ x.read A n) ≫ eqToHom (congrArg L.star e) := by
  obtain ⟨A,n,h,rfl⟩ := t.exists_place x.span a
  refine ⟨G.proj A h.ge ≫ x.read A n,fun B m _ e => ?_⟩
  obtain ⟨rfl,rfl⟩ := t.place_inj e
  simp

include x in
private lemma liftFace {I} {Z : D}
    (f : ∀ S, t.At I S → (Z ⟶ L.star S))
    (h : ∀ S T a b (r : L.admits S T), f S a ≫ L.step r = f T b) :
    ∃ p : Z ⟶ G.diagram.obj I, ∀ (A : Test P) n (e : A.val.face = I),
      p ≫ G.proj A e.ge ≫ x.read A n = f _ (t.here x.span A n e) := by
  choose y hy using fun (A : Test P) e =>
    x.realize (fun n => f _ (t.here x.span A n e)) (fun _ _ => h _ _ _ _)
  obtain ⟨p,q⟩ := G.liftExists y (by
    intro A B g e e'
    refine x.detect (fun n => ?_)
    obtain ⟨m,r⟩ := (t.often L x.span (leOfHom g) n).exists
    rw [hy,Category.assoc, ← x.square g r, ← Category.assoc,hy,
      h _ _ _ (t.here x.span B n e')])
  exact ⟨p,fun A n e => by rw [← Category.assoc,q A e,hy]⟩

variable [HasZeroMorphisms D]

private lemma tinyDetect (sd : Subdivision X) {I} {Z : D}
    (f g : Z ⟶ G.diagram.obj I)
    (h : ∀ (A : Test P) (e : A.val.face = I), Tiny A.val →
      f ≫ G.proj A e.ge = g ≫ G.proj A e.ge) : f = g := by
  have le : (1/20 : ℝ) ≤ 5 * P.T := by linarith [P.large]
  have pos : (0 : ℝ) < 1/20 := by norm_num
  have sub : base.Short (1/20) ≤ short P :=
    fun _ h => ⟨h.1,fun i hi => (h.2 i hi).mono le⟩
  let R := G.reduce (.short _ pos) (.short _ (pos.trans_le le)) sub sd rfl
  refine R.hom_ext (s:=I) (f:=f) (g:=g) (fun A e => ?_)
  exact h ⟨_,sub _ A.property⟩ e A.property.2

/-- The formal faces afford a view. -/
theorem view (sd : Subdivision X) :
    ∃ v : View L t G.diagram,
      ∀ {I} (A : Test P) (n) (a : t.At I (t.place A n)) (e : A.val.face = I),
        v.proj a = G.proj A e.ge ≫ x.read A n := by
  choose p hp using fun I S => projection x G (I:=I) (S:=S)
  have form {I} (A : Test P) (n) (a) (e : A.val.face = I) :
      p I (t.place A n) a = G.proj A e.ge ≫ x.read A n := by
    simpa using hp _ _ a A n e rfl
  refine ⟨⟨fun a => p _ _ a, ?_, ?_, ?_⟩, @form⟩
  · intro I J S T le a b r
    obtain ⟨A,m,e,rfl⟩ := t.exists_place x.span a
    obtain ⟨B,n,e',rfl⟩ := t.exists_place x.span b
    let f : A ⟶ B := homOfLE ((t.place_le ..).mp (L.turn r).le)
    rw [form A m a e, form B n b e', G.map_proj_assoc,Category.assoc,
      x.square f r, G.proj_map_assoc]
  · intro I Z f h
    obtain ⟨g,e⟩ := liftFace x G f h
    refine ⟨g,fun S a => ?_⟩
    obtain ⟨A,n,d,rfl⟩ := t.exists_place x.span a
    rw [form A n a d,e A n d]
  · intro I Z f g h
    refine tinyDetect G sd f g (fun A e tiny => x.detect (fun n => ?_))
    rw [Category.assoc,Category.assoc,← form A n (t.here x.span A n e) e]
    exact h _ (t.tiny_place _ _ tiny) _

end Beacon

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
