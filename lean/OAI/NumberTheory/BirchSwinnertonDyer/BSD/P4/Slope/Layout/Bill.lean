module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Grip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Tempo.Composition.Score
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme.Recital.Finite


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope.Layout
open SharedCat Rect P3.Stars Log Category

variable {n : ℕ} {C : Context} {p : Cfg}

open Snake

variable (D : Layout C p n)

abbrev Notes := ℝ → Wrd Unit
abbrev Rates := ℝ → Wide.Pole (Place ℚ)

/-- Global sufficient conditions for all compositions and recitals. -/
structure Bill (X : Notes) (r : Rates) : Prop where
  spacing : D.T.Spacing D.land X r
  pos (s : D.Q.Part) : (D.T.ribbon C X s).ceil C ≤ Wide.deg (r (faceTop s))
  neg i a : a ∈ D.neg i → (D.theme i).bar C X a ≤ Wide.deg (r a)

variable {D} {X Y : Notes} {r t : Rates} {i : Zig n}


/-! ## Support accounting -/

lemma hold {s : Set ℝ} {u : Set C.Supply} (h : s ⊆ C.piste u) :
    C.inBlockQ s ≤ C.supply.R u :=
  C.inBlockQ_mono (h.trans (C.subset_halo _))

lemma enters {s : Set ℝ} {u : Set C.Supply} (h : s ⊆ C.piste u) :
    ∀ x ∈ C.inBlock s, C.R.W.aAQ x ∈ C.supply.R u :=
  fun x hx => hold h ((C.mem_inBlockQ x).2 hx)

variable (D)

abbrev Slots i := RawOver (shard C.supply D.s i)

abbrev patch {i} (s : D.K.Look i) := (D.Q.lift i).obj s

lemma patch_sub (s : D.K.Look i) :
    ((D.patch s).val : Set ℝ) ⊆ C.area (zone D.s i) :=
  (Finset.coe_subset.mpr s.property.1).trans (D.on_district i)

lemma covers (s : D.K.Look i) :
    C.inBlockQ ↑(D.patch s).val ≤ shard C.supply D.s i :=
  hold (D.patch_sub s)

lemma carries (s : D.K.Look i) {A B : Log.Raw C.R.A} (f : A ⟶ B)
    (h : f.over (C.inBlock ↑(D.patch s).val)) :
    (C.Q.map f).over (shard C.supply D.s i) :=
  fun i j => enters (D.patch_sub s) _ (h i j)

/-- Integer support over a face can be evaluated there. -/
abbrev stamp (s : D.K.Look i) : RawOver (C.inBlock ↑(D.patch s).val) ⥤ D.Slots i :=
  RawOver.baseChange C.R.W.aAQ (enters (D.patch_sub s))


private lemma union_sub {s t : Finset ℝ} {u v : Set C.Supply}
    (hs : (s : Set ℝ) ⊆ C.piste u) (ht : (t : Set ℝ) ⊆ C.piste v) :
    ((s ∪ t : Finset ℝ) : Set ℝ) ⊆ C.piste (u ∪ v) := by
  rw [Finset.coe_union]
  exact Set.union_subset (hs.trans (C.piste_mono Set.subset_union_left))
    (ht.trans (C.piste_mono Set.subset_union_right))

/-- The whole theme support can also be evaluated at the joint module. -/
private abbrev joint (j : Fin n) : RawOver (C.inBlock ↑(D.theme j).all) ⥤
    overFull C.supply (D.s.v j.castSucc) (D.s.a j) (D.s.v j.succ) :=
  RawOver.baseChange C.R.W.aAQ
    (enters (union_sub (union_sub (D.pin _) (D.nin _)) (D.pin _)))

private lemma paired (j : Fin n) :
    orderedSpan (C.inBlock ↑(D.theme j).AL) (C.inBlock ↑(D.theme j).BA) ≤
      AddSubgroup.comap C.R.W.aAQ
        (twoSpan C.supply (D.s.v j.castSucc) (D.s.a j) (D.s.v j.succ)) := by
  rw [orderedSpan, AddSubgroup.closure_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change C.R.W.aAQ (x * y) ∈ twoSpan C.supply _ _ _
  rw [map_mul]
  exact mul_mem_orderedSpan (enters (union_sub (D.pin _) (D.nin _)) x hx)
    (enters (union_sub (D.nin _) (D.pin _)) y hy)


abbrev Traveler := Walk C.supply D.s

variable {D}

namespace Bill
variable (H : D.Bill X r)

include H in
lemma composition : D.T.Composition C D.front X r :=
  ⟨D.lived.mono D.on_front, D.firm.tuned, H.spacing.sub D.on_front, H.pos⟩

include H in
lemma recital (j : Fin n) : (D.theme j).Recital C X r :=
  ⟨D.lived.mono (D.on_theme j), rfl, H.spacing.sub (D.on_theme j),
    fun s => H.pos (D.patch (i := .both j) s), H.neg j⟩

/-- Global positive score. -/
abbrev row : D.Q.Part ⥤ Log.Raw C.R.A := H.composition.score

@[instance_reducible]
def form : Print C.supply D.s D.Q where
  row := H.row ⋙ C.Q
  supported {_ _ s} u := D.carries s _ (H.composition.score_map_over ((D.Q.lift _).map u))

private lemma catches (e : ℤ) (j : Fin n) (h : e < (D.pos j.castSucc).card) :
    H.form.Grabs e j :=
  let w := H.recital j
  let X := w.positive.within (C.inBlock_mono (Finset.coe_subset.mpr (D.theme j).pos_all))
  of_factor (D.joint j)
    (fun _ hf i k => D.paired j (hf i k)) X e
    (w.factorization X rfl 0)
    (fun F _ => w.quasiIsoAt X rfl 0 F e (by rw [add_zero]; exact h))


abbrev clip (s : D.Q.Part) : RawOver (C.inBlock ↑s.val) :=
  RawOver.lift _ (H.composition.score_obj_over s)

abbrev stamped (s : D.K.Look i) : D.Slots i :=
  (H.form.border i).obj s

lemma stamped_eq (s : D.K.Look i) : H.stamped s = (D.stamp s).obj (H.clip (D.patch s)) := rfl

abbrev arrow {s t : D.K.Look i} (u : s ⟶ t) : H.stamped s ⟶ H.stamped t :=
  (H.form.border i).map u

variable (J : D.Bill Y t)

/-- Maps on the common front, supported at each face. -/
structure Map where
  clip (s : D.Q.Part) : H.clip s ⟶ J.clip s
  natural {s t : D.Q.Part} (u : s ⟶ t) :
    H.row.map u ≫ (clip t).raw = (clip s).raw ≫ J.row.map u

variable (W : D.Traveler)

abbrev pan := H.form.pan W

theorem snow {m : ℤ} (k : D.K.Long m) : Snow 1 (m + 4) (H.pan W) :=
  H.form.snow W _ fun e he j => H.catches e j (by
    have h : max 1 m + 10 ≤ (D.pos j.castSucc).card := k (.left j)
    omega)

variable {H J} (f : H.Map J)

abbrev Map.arrow (s : D.K.Look i) : H.stamped s ⟶ J.stamped s :=
  (D.stamp s).map (f.clip (D.patch s))

@[instance_reducible]
def Map.pan : H.pan W ⟶ J.pan W :=
  H.form.map J.form W (Functor.whiskerRight (show H.row ⟶ J.row from
    ⟨fun s => (f.clip s).raw, fun _ _ u => f.natural u⟩) C.Q)
    (fun _ s => (f.arrow s).raw_over)

lemma Map.pan_app (s : D.K.Look i) :
    (f.pan W).app s = (W.give i).map (f.arrow s) := rfl

end Bill
end BSD.P4.Slope.Layout

end OAI.NumberTheory.BirchSwinnertonDyer
