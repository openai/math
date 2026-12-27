module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Merge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Stability
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Transfer of fixed-width deals

* through saturated inclusions;
* through averages;
* through limits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.P2.Assembly
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat

variable {ι : Type} {P : ι → Pencil} {g : Goal P} {t : Tariff} {w : ℝ}

private lemma le_zero {A : Arith.{0}} [Shifts A] {X : A.C} (v s) (K U : Cut X) :
    (cutTests X).le v s K U ↔ (A.sector v s).miss K U U = 0 := by
  rw [Depth.miss_zero, sup_idem]
  rfl

section Mono

variable {A : Arith.{0}} [Shifts A] {Y : A.C} {S : Table P (Cut Y)}

lemma Deal.rat (h : Deal g t w (cutTests Y) S) {Q : Pole} (hq : 0 ≤ Q) :
    Rational (S.cut Q) :=
  (h.price (.fee hq)).1

lemma Deal.pull [Neutral Y] (h : Deal g t w (cutTests Y) S)
    {X : A.C} [Neutral X] (f : X ⟶ Y) [Mono f] (h0 : S.cut 0 ≤ pushCut f ⊤) :
    Deal g t w (cutTests X) (S.map (pullCut f)) := by
  have cut {Q : Pole} (hq : 0 ≤ Q) :
      pushCut f (pullCut f (S.cut Q)) = S.cut Q := by
    rw [pushCut_pullCut]
    exact inf_eq_right.mpr ((h.models.cut_anti le_rfl hq).trans h0)
  have hm : RoomMap (pushCut f) :=
    ⟨pushCut_inf _,pushCut_sup _,size_pushCut_mono _⟩
  have cheap {U : Cut Y} {c} (hu : (cutTests Y).costLe U c) :
      (cutTests X).costLe (pullCut f U) c :=
    ⟨hu.1.pull _, (neg_le_neg (hu.1.cutDeg_le_pull _)).trans hu.2⟩
  refine {
    models := (Table.models_map_iff hm).mp (h.models.congr ⟨cut,?_⟩)
    price := fun hq => cheap (h.price hq)
    jet := fun _ _ _ => cheap (h.jet ..)
    span := ?_
    direct := ?_
  }
  · funext i x a
    dsimp [Table.map]
    rw [pushCut_pullCut]
    exact inf_eq_right.mpr ((h.models.jet_le ..).trans h0)
  · intro v a b hab d
    obtain ⟨ha,hb⟩ := hab.nn
    rw [← Depth.miss_zero]
    dsimp [Table.map]
    rw [← Depth.miss_push _ f ((h.rat le_rfl).pull f)
          ((h.rat ha).pull f) ((h.rat hb).pull f),
        cut le_rfl, cut ha, cut hb, Depth.miss_zero]
    exact h.span hab d
  · intro v d a b hab
    obtain ⟨ha,hb⟩ := hab.nn
    dsimp [Table.map]
    rw [le_zero, ← Depth.miss_push _ f ((h.rat ha).pull f)
          ((h.rat hb).pull f) ((h.rat hb).pull f),
        cut ha, cut hb, ← le_zero]
    exact h.direct hab

end Mono

section Merge

variable {I : Type} {B : Arith.{0}} [Shifts B] {A : I → Arith.{0}} [∀ i, Shifts (A i)]
    {X : ∀ i, (A i).C} {Y : B.C}

private def Paid (u : Filter I) (f : (∀ i, Cut (X i)) → Cut Y)
    (x : ∀ i, Cut (X i)) :=
  (∀ᶠ i in u, Rational (x i)) ∧ Rational (f x)

private lemma Deal.merge {u : Filter I} [u.NeBot]
    {S : ∀ i, Table P (Cut (X i))}
    (h : ∀ᶠ i in u, Deal g t w (cutTests (X i)) (S i))
    {f : (∀ i, Cut (X i)) → Cut Y} (hm : RoomMerge u f)
    (cheap : ∀ {x c}, (∀ᶠ i in u, (cutTests (X i)).costLe (x i) c) →
        (cutTests Y).costLe (f x) c)
    (zero : ∀ {x y z} (v d), Paid u f x → Paid u f y → Paid u f z →
        (∀ᶠ i in u, ((A i).sector v d).miss (x i) (y i) (z i) = 0) →
        (B.sector v d).miss (f x) (f y) (f z) = 0) :
    Deal g t w (cutTests Y) (Table.merge f S) := by
  have price {a c} (hp : Price t w a c) :
      (cutTests Y).costLe ((Table.merge f S).cut a) c :=
    cheap (h.mono fun _ hi => hi.price hp)
  have pd {a} (ha : 0 ≤ a) : Paid u f (fun i => (S i).cut a) :=
    ⟨h.mono fun _ hi => hi.rat ha,(price (.fee ha)).1⟩
  refine {
    models := hm.models (h.mono fun _ hi => hi.models)
    price := price
    jet := fun i x a => cheap (h.mono fun _ hi => hi.jet i x a)
    span := ?_
    direct := ?_
  }
  · intro v a b hab d
    obtain ⟨ha,hb⟩ := hab.nn
    rw [← Depth.miss_zero]
    exact zero v d (pd le_rfl) (pd ha) (pd hb)
      (h.mono fun _ hi => (Depth.miss_zero ..).mpr (hi.span hab d))
  · intro v d a b hab
    obtain ⟨ha,hb⟩ := hab.nn
    rw [le_zero]
    exact zero v d (pd ha) (pd hb) (pd hb)
      (h.mono fun _ hi => (le_zero ..).mp (hi.direct hab))

end Merge

lemma pack_deal {I : Type} [Fintype I] [Nonempty I] {A : Arith.{0}} [Shifts A]
    {X : I → A.C} [∀ i, Neutral (X i)]
    (W : I → A.C) [∀ i, Neutral (W i)] (hw : ∑ i, mass (W i) = 1)
    {S : ∀ i, Table P (Cut (X i))}
    (h : ∀ i, Deal g t w (cutTests (X i)) (S i)) :
    Deal g t w (cutTests _) (Table.merge (pack W) S) := by
  have hm : RoomMerge ⊤ (pack (X := X) W) :=
    ⟨pack_inf W, pack_sup W, fun x r hr => by
        simp_rw [size_pack, eventually_top.mp hr, ← Finset.mul_sum, hw, mul_one],
      fun h => congrArg _ (funext (eventually_top.mp h))⟩
  refine Deal.merge (.of_forall h) hm ?_ ?_
  · intro x c hx
    have p i := (eventually_top.mp hx i).1
    refine ⟨rational_pack W p, neg_le.mp (le_trans ?_ (le_cutDeg_pack W p))⟩
    calc -c = ∑ i, -c * mass (W i) := by rw [← Finset.mul_sum, hw, mul_one]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                                  (neg_le.mp (eventually_top.mp hx i).2) (mass_nonneg _)
  · intro x y z v d hx hy hz he
    rw [Depth.miss_pack W _ (eventually_top.mp hx.1) (eventually_top.mp hy.1)
      (eventually_top.mp hz.1)]
    simp [eventually_top.mp he]

open BSD.H.Bundles.ALimit

lemma limit_deal {I : Type} {A : I → Arith.{0}} {u : Ultrafilter I}
    [CountablyIncomplete u] [∀ i, FrameCompat (A i)] [∀ i, Shifts (A i)]
    (r : Receipt A u) [Shifts r.arith]
    (hr : ∀ v d, r.arith.sector v d = r.depth (fun i => (A i).sector v d))
    (X : Fam A u)
    {S : ∀ i, Table P (Cut (X.rep i))}
    (h : ∀ᶠ i in u, Deal g t w (cutTests (X.rep i)) (S i)) :
    Deal g t w (cutTests _) (Table.merge (r.cut X) S) := by
  have hm : RoomMerge u (r.cut X) :=
    ⟨r.cut_inf X,r.cut_sup X,fun x a ha =>
      tendsto_nhds_unique (r.tendsto_size X x)
        (tendsto_const_nhds.congr' (ha.mono fun _ => Eq.symm)), r.cut_congr X⟩
  refine Deal.merge h hm ?_ ?_
  · intro x c hx
    obtain ⟨p,d⟩ := r.le_cut X x tendsto_const_nhds
      (hx.mono fun _ hi => ⟨hi.1,neg_le.mp hi.2⟩)
    exact ⟨p,neg_le.mp d⟩
  · intro x y z v d hx hy hz he
    exact tendsto_nhds_unique
      (Receipt.tendsto_miss (X := X) hx hy hz (sector_cost v d) (hr v d))
      (tendsto_const_nhds.congr' (he.mono fun _ => Eq.symm))



/-- One seat of a batch: prior at which to take the saturated
subbundle. -/
structure Seat where
  prior : Pole
  big : 0 ≤ prior
  pin : prior.IsPin

namespace Station

variable {W : ℝ} (s : Station g t W)

def room (x : Seat) : Cut s.T := s.S.cut x.prior

lemma serve_seat (x : Seat) :
    Deal g t (W - x.prior.width) (cutTests s.T) (s.S.prior x.prior) :=
  s.serve x.big x.pin

lemma room_clear (x : Seat) : Clear (s.room x) := by
  have h := (s.serve_seat x).price (.pin le_rfl (fun _ => rfl))
  simp only [Table.prior, add_zero] at h
  exact clear_of_nonneg h.1 (neg_nonpos.mp h.2)

def obj (x : Seat) : s.A.C := sat (s.room x)
def emb (x : Seat) : s.obj x ⟶ s.T := (sat (s.room x)).arrow

instance (x) : Neutral (s.obj x) := (s.room_clear x).neutral
instance (x) : Mono (s.emb x) := inferInstanceAs (Mono (sat ..).arrow)

def lot (x : Seat) : Table P (Cut (s.obj x)) :=
  (s.S.prior x.prior).map (pullCut (s.emb x))

lemma image (x : Seat) : pushCut (s.emb x) ⊤ = s.room x := by
  exact (pushCut_arrow_top _).trans (s.room_clear x).rational.liftCut_sat

lemma deal_lot (x) : Deal g t (W - x.prior.width) (cutTests _) (s.lot x) :=
  (s.serve_seat x).pull _ (by simp [s.image,Table.prior,room])

lemma image_cut (x) {Q} (hq : 0 ≤ Q) :
    pushCut (s.emb x) ((s.lot x).cut Q) = s.S.cut (x.prior + Q) := by
  dsimp [lot,Table.prior,Table.map]
  rw [pushCut_pullCut,s.image,inf_eq_right]
  simpa [Table.prior,room] using (s.serve_seat x).models.cut_anti le_rfl hq

lemma image_jet (x i z a) :
    pushCut (s.emb x) ((s.lot x).jet i z a) = s.S.jet i z a ⊓ s.room x := by
  dsimp [lot,Table.prior,Table.map]
  rw [pushCut_pullCut,s.image]
  exact inf_eq_right.mpr inf_le_right

lemma zero_lot (x) : (s.lot x).cut 0 = ⊤ := by
  apply pushCut_injective (s.emb x)
  rw [s.image_cut x le_rfl,s.image, add_zero]
  rfl

lemma mass_obj (x) : mass (s.obj x) = (W - x.prior.width)⁺ := by
  have h := (s.deal_lot x).models.size_eq le_rfl
  rw [s.zero_lot,Pole.width_zero,sub_zero,size_top] at h
  exact h

lemma room_anti {x y : Seat} (h : y.prior ≤ x.prior) : s.room x ≤ s.room y := by
  simpa [Table.prior,room,add_sub_cancel] using
    (s.serve_seat y).models.cut_anti le_rfl (sub_nonneg.mpr h)

open scoped Classical in
def lane (x y : Seat) : s.obj x ⟶ s.obj y :=
  if h : y.prior ≤ x.prior then
    Subobject.ofLE _ _ ((s.room_clear x).rational.sat_mono
      (s.room_clear y).rational (s.room_anti h))
  else 0

lemma lane_emb {x y : Seat} (h : y.prior ≤ x.prior) :
    s.lane x y ≫ s.emb y = s.emb x := by
  rw [lane,_root_.dite_eq_left h]
  exact Subobject.ofLE_arrow _

lemma lane_id (x) : s.lane x x = 𝟙 _ :=
  (cancel_mono (s.emb x)).mp ((s.lane_emb le_rfl).trans (Category.id_comp _).symm)

lemma lane_add {x y z : Seat} (h : y.prior ≤ x.prior) (k : z.prior ≤ y.prior) :
    s.lane x y ≫ s.lane y z = s.lane x z := by
  rw [← cancel_mono (s.emb z), Category.assoc,
    s.lane_emb k, s.lane_emb h, s.lane_emb (k.trans h)]

lemma lane_cut {x y : Seat} {Q} (hq : 0 ≤ Q) (h : x.prior = y.prior + Q)
    {D} (hd : 0 ≤ D) :
    pushCut (s.lane x y) ((s.lot x).cut D) = (s.lot y).cut (Q + D) := by
  have k : y.prior ≤ x.prior := h.ge.trans' (le_add_of_nonneg_right hq)
  apply pushCut_injective (s.emb y)
  rw [← pushCut_comp,s.lane_emb k,s.image_cut _ hd,
    s.image_cut _ (add_nonneg hq hd),h,add_assoc]

lemma lane_jet {x y : Seat} {Q} (hq : 0 ≤ Q) (h : x.prior = y.prior + Q)
    (i z a) :
    pushCut (s.lane x y) ((s.lot x).jet i z a) =
      (s.lot y).jet i z a ⊓ (s.lot y).cut Q := by
  have k : y.prior ≤ x.prior := h.ge.trans' (le_add_of_nonneg_right hq)
  apply pushCut_injective (s.emb y)
  rw [← pushCut_comp,s.lane_emb k,s.image_jet,
      pushCut_inf,s.image_jet,s.image_cut _ hq,← h]
  change _ = _ ⊓ s.room x
  rw [inf_assoc, inf_eq_right.mpr (s.room_anti k)]

end Station
end BSD.P2.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
