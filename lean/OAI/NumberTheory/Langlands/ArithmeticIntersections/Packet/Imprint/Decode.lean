module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Plates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Setting
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Semantics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Reading Book amounts in a larger space

Via a length-preserving embedding identifying the slots with the
key copies in the slots apparatus. Thus the seams theorem there also
identifies the triangle ranks in Book.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint

open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

def Page.chart (P : Page G) : Chart G ℝ := ⟨P.p.pack, P.base⟩

namespace Book

variable {S : Space} {B : Book G} {A : Slots G ℝ S}

structure Decode (B : Book G) (A : Slots G ℝ S) where
  F : B.carrier.NomEmb S
  slot : ∀ p f, F (B.slot p f) = p.fill (A.core p.pack f)

namespace Decode

variable (k : Decode B A) (P Q : Page G)


/-! Send to the larger space and place in key coordinates. -/

private abbrev inlay {a : Mat} (e : Frame a) (x : B.carrier.pred a) : Cut S :=
  Cut.place e (k.F x)

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

private def coords (P : Page G) : Frame P.p.shape := P.p.frame.choose
private lemma coords_range : (coords P).range = ↑P.p.pack.keys := P.p.frame.choose_spec

private lemma here : Here {P.p.wire} (coords P) := by
  intro j hj
  rw [coords_range] at hj
  exact ⟨P.p.pack.keys_zone hj, P.p.pack.snd_of_mem_keys hj⟩

private lemma direct (ne : P.p.wire ≠ Q.p.wire) :
    DirectKeys (coords P).range (coords Q).range :=
  (here P).direct (here Q) (by simpa using ne)

end

private lemma slot_key (b) :
    k.inlay (coords P) (B.slot P.p b) = A.atPack P.p.pack b := by
  rw [inlay,k.slot,P.p.setting _ _ (coords_range P)]
  rfl

private lemma full_key :
    k.inlay (coords P) ⊤ = (A.obj P.chart).hi := by
  change _ = Cut.axis P.p.pack.keys
  ext
  simp [inlay,Cut.axis,coords_range]

private lemma base_key :
    k.inlay (coords P) (B.slot P.p P.base) = (A.obj P.chart).lo :=
  k.slot_key P _

private lemma sheet_key (x) :
    k.inlay (coords P) (B.slot P.p (P.base+x)) = A.slot P.chart x :=
  k.slot_key P _

private lemma inlay_sup {a : Mat} (e : Frame a) (x y : B.carrier.pred a) :
    k.inlay e (x ⊔ y) = k.inlay e x ⊔ k.inlay e y := by simp [inlay,Cut.place_sup]

private lemma inlay_finset {a : Mat} (e : Frame a) {κ : Type}
    (s : Finset κ) (f : κ → B.carrier.pred a) :
    k.inlay e (s.sup f) = s.sup fun i => k.inlay e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inlay]
  | @insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, inlay_sup, ih]

private lemma inlay_rank {a : Mat} (e : Frame a) (x : B.carrier.pred a) :
    (k.inlay e x).rk = B.carrier.len x := by
  rw [inlay, Cut.rk_place]
  exact k.F.len_app x

private lemma twice (ne : P.p.wire ≠ Q.p.wire) (x y) :
    k.inlay (direct P Q ne).frame (B.carrier.rect x y) =
      k.inlay (coords P) x ⊗ᵤ k.inlay (coords Q) y := by
  simp only [inlay]
  rw [Cut.tensor_place_of (direct P Q ne), RawPP.Hom.app_rect]

private lemma denominator_twice (ne : P.p.wire ≠ Q.p.wire) :
    k.inlay (direct P Q ne).frame (B.denominator P Q) = (A.box P.chart Q.chart).lo := by
  rw [denominator, inlay_sup, k.twice P Q ne, k.twice P Q ne, full_key, full_key, base_key, base_key]
  rfl

private lemma plate_twice (ne : P.p.wire ≠ Q.p.wire) (i X Y) :
    k.inlay (direct P Q ne).frame (B.plate P Q i X Y) =
      A.rect P.chart Q.chart (.single i X) (.single i Y) := by
  rw [plate,inlay_sup,k.twice P Q ne,sheet_key,sheet_key,k.denominator_twice P Q ne]
  rfl

include k

private lemma amount (ne : P.p.wire ≠ Q.p.wire) {κ : Type} [Fintype κ] (i : κ → ℝ) (X Y : κ → Profile G) :
    B.amount P Q i X Y =
      (A.box P.chart Q.chart).size (A.menu P.chart Q.chart
        (fun j => .single (i j) (X j)) (fun j => .single (i j) (Y j))) := by
  let e := (direct P Q ne).frame
  rw [Book.amount, ← k.inlay_rank e, ← k.inlay_rank e, inlay_sup, inlay_finset]
  simp only [e, k.denominator_twice P Q ne, k.plate_twice P Q ne]
  rfl

theorem triangle [T2Space G] (s : A.Seams)
    (ne : P.p.wire ≠ Q.p.wire) (f : Profile G) (lsc : LowerSemicontinuous f) :
    B.TriangleNumber P Q f (A.number f P.width Q.width) := by
  have sep : P.chart.wire ≠ Q.chart.wire := ne
  have h := s.toGenerated.pair sep
  have width : ∀ R : Page G, R.width = R.chart.width := by
    intro R
    rw [Page.width, ← R.p.size_eq]
    rfl
  rw [width, width, ← s.size sep]
  constructor
  · intro κ _ i X Y pass
    rw [k.amount P Q ne]
    apply Ivl.size_mono
    exact sup_le le_sup_left (Finset.sup_le fun j _ => by
      obtain ⟨_,pa,_,pb,ax,by',test⟩ := pass j
      exact h.general_patch f lsc pa pb _ _ ax by' test (i j))
  · intro E infinite x lt
    by_contra! bad
    apply lt.not_ge
    rw [← s.generate sep f infinite]
    refine A.triOn_induction P.chart Q.chart f E
      (r := fun X => (A.box P.chart Q.chart).size X ≤ x)
      (isClosed_le (Cut.continuous_rk.sub continuous_const) continuous_const)
      (fun κ _ i s t hits pass => ?_)
    have le := bad κ inferInstance i s t hits pass
    rw [k.amount P Q ne] at le
    exact le

end Decode
end Book
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint
