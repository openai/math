module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.FacesLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Portrait

/-! Positioning a face. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

open Track Filter Refinement
open scoped RootOrder Topology ERankMetric

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)

attribute [local irreducible] QSlot

local notation "H" => hall R p n B.ord
local notation "F" => R.framem (p.val ^ n)

variable {D : Fine p I} {U : Plain I} (l : D ≤ zoom p U)

namespace Imprint

variable (s : SeatMode p)

local notation "A" => M.face n s
local notation "G" => Drama.program (A)
local notation "P" => Drama.pod (A) B

local notation "T" => cue M n (M.face_tape s)

/-- Agreement in measured form (passive link). -/
def link : (H).Link P (zoom p) where
  mono := TMap.monotone (Twist.ordMap _)
  base := by simp [zoom]
  atEq := pay ((T).txn B)
  nat e e' f g := pay_naturality _ _ _ f.le g.le
  tick := meter_pay _ ((T).unit B) _

local notation "Vw" => Pod.Link.view (link M n B s)


attribute [-instance] hasImage_comp_iso

private theorem advance {C E L : Type*} [Category* C] [Category* E] [Category* L] [Abelian L]
    (j : C ⥤ E) (Q : E ⥤ L) (m : C ⥤ L) (k : m ≅ j ⋙ Q)
    {x y z : C} {w : E} {a b c d : L}
    (h : d ≅ m.obj x) (i : d ≅ a) (u : m.obj y ≅ b)
    (t : x ≅ z) (p : a ≅ c)
    {v : m.obj z ⟶ c} {r : y ⟶ z} {f : b ⟶ c} {g : a ⟶ Q.obj w} {e : j.obj x ⟶ w}
    (inc : m.map r ≫ v = u.hom ≫ f)
    (pay : i.hom ≫ p.hom = (h.hom ≫ m.map t.hom) ≫ v)
    (seat : i.hom ≫ g = (h.hom ≫ k.hom.app x) ≫ Q.map e) :
    imageSubobject ((f ≫ p.inv) ≫ g) =
      imageSubobject (Q.map (j.map (r ≫ t.inv) ≫ e)) := by
  have back : v ≫ p.inv = m.map t.inv ≫ h.inv ≫ i.hom := by
    rw [← cancel_mono p.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, Category.assoc, pay, Category.assoc, Iso.inv_hom_id_assoc,
      ← m.map_comp_assoc, Iso.inv_hom_id, m.map_id, Category.id_comp]
  rw [← Subobject.image_comp_epi u.hom, ← Category.assoc, ← Category.assoc, ← inc,
    Category.assoc (m.map r), back, ← m.map_comp_assoc]
  simp only [Category.assoc, seat, Iso.inv_hom_id_assoc, k.hom.naturality_assoc,
    Functor.comp_map, Q.map_comp, Subobject.image_comp_epi]

/-- At measurement the footprint through the pinhole is also the image
seen through the lens, recovering K from the measured frame. -/
lemma position_K :
    ((Vw).position l).push (lens M n B U).hom =
      ((panel M n B s).K (hang R.ref U) (gap l)).fmap Tray.fold := by
  rw [View.position_image, ← Subobject.image_comp, ← pinhole_image M n B (M.face_tape s)]
  let txn := signal M n B (M.face_tape s)
  let m := R.apply (p.val ^ n) (M.palettePlus n B.s)
  let u := Sh.Γpush m ((G).mat B)
  have im := advance (peer M n B) (poolTest R p n B.booth) m (budget (M.plus_le n B.s))
    ((budget (M.le_plus n B.s)).app _) (intake n B U)
    (u.app D) (txn.app U) (pay txn rfl)
    (u.hom.naturality (homOfLE l)) (pay_step txn U) (lens_curtain M n B U)
  exact im

end Imprint

end BSD.P3.Timepiece.Escapement

end

/-! Development of the portrait. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

open Track Filter Refinement
open scoped RootOrder Topology ERankMetric

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)

attribute [local irreducible] QSlot

local notation "H" => hall R p n B.ord
local notation "Y" => Γ (Pod.X H)
local notation "V" => Window.ray R p n B.booth

namespace Imprint
open Subobject

local notation "a!" => (fun s => Drama.pod (M.face n s) B)
local notation "vw" => (fun s => Pod.Link.view (link M n B s))

variable {s t : SeatMode p}

private theorem send {D D' : Fine p I} {U : Plain I}
    (l : D ≤ zoom p U) (l' : D' ≤ zoom p U)
    {f : End Y} {g : End V}
    (eq : f.app U ≫ (lens M n B U).hom =
      (lens M n B U).hom ≫ (g.app (hang R.ref U)).hom)
    (h : ((panel M n B s).K (hang R.ref U) (gap l)).push (g.app _) ≤
        (panel M n B t).K (hang R.ref U) (gap l')) :
    ((vw s).position l).push (f.app U) ≤ (vw t).position l' := by
  rw [← push_le_push_iff (lens M n B U).hom, ← push_comp, eq, push_comp,
    position_K, position_K]
  have k := fmap_mono Tray.fold h
  rw [fmap_push] at k
  exact k

lemma turn {α β : ℝ} {E : Set ℝ}
    (hs : Window.Still p s α E) (ht : Window.Still p t β E) :
    (vw s).Sends ((vw t).wind (α - β)) (ticks M n B E) := by
  intro D U l
  exact send M n B l (View.turn _ l)
    (lens_ticks M n B U E)
    (Window.turn _ _ _ _ hs ht (by simp [View.twist_zoom]))

local notation "Z" => hall R p n B.booth
local notation "L" => hallLink R p n B.sub_booth

lemma fromBooth {θ : End (W R p n)} (h : (Z).Shows θ) :
    (a! .relative).Shows θ := by
  obtain ⟨η, w⟩ := h
  rw [← (Z).decode.mp w, ← (L).back_code]
  apply (link M n B .relative).induce
  intro D U l
  obtain ⟨g, hg⟩ := print_rayOp R p n B η
  refine send M n B l l ?_ (Window.preserve_relative _ _ _ _ g)
  rw [lens_recover]
  have a := CommSq.vert_comp ⟨(L).fits (Γmap η) (D := U) rfl⟩ ⟨hg (hang R.ref U)⟩
  exact a.w

lemma push_test {C : Type*} [Category* C] [Abelian C] [LengthInf C] {a b : C} (e : a ≅ b)
    {s : ℕ → Subobject a} {t : Subobject a}
    (h : Tendsto (fun k => (s k).push e.hom) atTop (𝓝 (t.push e.hom))) :
    Tendsto s atTop (𝓝 t) := by
  simpa only [Function.comp_def, ← push_comp, e.hom_inv_id, push_id] using
    ((ERankMetric.continuous_push e.inv).tendsto _).comp h

def develop : Portrait M n B where
  link := link M n B
  e := ticks M n B
  meter := ticks_code M n B
  turn := turn M n B
  fromBooth := fromBooth M n B
  lim := by
    intro D U l
    apply push_test (lens M n B U)
    simp only [position_K]
    have w := LengthInf.isometry_ambient.continuous.tendsto _ |>.comp
      (Window.converge R p n B.booth (x := hang R.ref U) (q := gap l))
    exact w

end BSD.P3.Timepiece.Escapement.Imprint
end
end OAI.NumberTheory.BirchSwinnertonDyer
