module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Scene.Plan.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Meter.API

/-!
# Paying for the pivot faces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars Common P4 Raw Formal Push Beach
open scoped Formal.Lengths

namespace Scene.Plan

variable {C : Context} {S : Finset Nat.Primes} {P : Pulse} {I : Finset ℝ} {r : ℝ}
variable {s : Scene C S P I r} {M : FRep (GalS ℚ S)} {q : SPlace ℚ S}
    (d : s.Plan M q) (D : Sheet C)

local notation "J" => I.erase r

def billOffset :=
  Meter.toll P (J).card (d.o r)

abbrev cube := s.order.embedding.pull (d.kernelFaces D)

abbrev star (s : Scene C S P I r) (α) :=
  (s.here (s.order.face α)).val

abbrev lot (s : Scene C S P I r) (D : Sheet C) (M : FRep (GalS ℚ S)) (α) :=
  X D M (s.here (s.order.face α))

lemma natural {σ τ} (f : σ ⟶ τ)
    (rts : (s.here σ).val.root = (s.here τ).val.root) :
    (d.kernelFaces D).map f ≫ (d.pointer D q).app τ =
      (d.pointer D q).app σ ≫ (guests C).map
        (((D.shift D (s.here σ).val (s.here τ).val M.ab).localMap q.val).mapL) := by
  rw [← actual_same D M q.val (s.A.stars.map f) rts]
  exact (d.pointer D q).naturality f

private lemma receipt {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {X X' : B} {E E' U U' L L' : A}
    {f : X ⟶ X'} {e : X ⟶ F.obj E} {e' : X' ⟶ F.obj E'}
    {i : E ⟶ U} {i' : E' ⟶ U'}
    {p : X ⟶ F.obj L} {p' : X' ⟶ F.obj L'}
    {a : U ⟶ L} {a' : U' ⟶ L'}
    {b : U ⟶ U'} {l : L ⟶ L'}
    (nat : f ≫ p' = p ≫ F.map l)
    (t : e ≫ F.map i ≫ F.map a = p)
    (t' : e' ≫ F.map i' ≫ F.map a' = p')
    (sq : b ≫ a' = a ≫ l)
    (m : Mono (F.map a')) :
    f ≫ e' ≫ F.map i' = e ≫ F.map (i ≫ b) := by
  rw [← cancel_mono (F.map a')]
  simp only [Category.assoc, t', nat, F.map_comp, ← t]
  rw [← F.map_comp a, ← F.map_comp b, sq]

variable {ε : ℝ} (sm : Slim P ε) (w : P.Width I r D.width ε)
include sm w

lemma metered :
    FinLen (((cubeFr J).cochain (d.cube D)).homology (J).card) ∧
      flen (((cubeFr J).cochain (d.cube D)).homology (J).card) =
        D.volume * Real.log (Nat.card M.obj) * P.bill (J).card d.billOffset ε := by
  have hi := d.high D sm w
  have same (α) : d.poleAt (s.order.face α) = d.o r :=
    congrArg d.o (s.order.first_face α)
  have high (α) : (lot s D M α).High (d.o r) := same α ▸ hi _
  have rt (α) : (star s α).root = r := s.order.face_root s.toTester α
  choose e h using fun α => d.inspect_at D _ q hi (s.short α) _ (same α) (high α)
  refine Meter.read D M.ab P _ r (Finset.notMem_erase _ _) _ sm.pos sm.width w.root ?_
    (d.o r) ?_ (star s) ?_ (fun α => (s.short α).sound) rt
    (fun _ => s.src.face _) (s.order.face_wind s.toTester)
    high _ e ?_
  · exact fun i m => w.leaf i (Finset.mem_erase.mp m).2 (Finset.mem_erase.mp m).1
  · unfold Meter.toll
    linarith [d.charge,pow_pos sm.pos 2]
  · exact fun _ _ lt => s.src.mono (s.order.le_face.mpr lt)
  intro α β f
  exact receipt (guests C)
    (d.natural D (s.order.embedding.functor.map f) ((rt α).trans (rt β).symm))
    (h α) (h β) (Wide.Hom.mapTotal_expand ..)
    (inferInstanceAs (Mono ((guests C).map ((lot s D M β).expand q.val))))

lemma pay (fin : FinLen ((d.cut D).Q (J).card)) :
    flen ((d.cut D).Q (J).card) ≤
      D.volume * Real.log (Nat.card M.obj) * P.bill (J).card d.billOffset ε := by
  obtain ⟨finCube,eq⟩ := d.metered D sm w
  obtain ⟨f,e⟩ := s.order.capstone (d.cut D) (d.epi D (d.high D sm w))
  exact (flen_le_of_epi f finCube fin).trans eq.le

end Scene.Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
