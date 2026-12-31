module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Supplement

/-!
# Containment of a rectangle in a slit

The predicate is independent even of tray system and spectators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Street

lemma Street.Mark.clip {I : Type} [Fintype I] {B : Street I}
    {x y : B.Mark} {i : I} {s : ℝ} (hs : 0 < s) (w : Shape I)
    (h : x.val (w.set i s hs) ≤ y.val (w.set i s hs)) :
    (B.axis i s ⊓ x).val w ≤ y.val w := by
  rcases le_total (w i) s with h'|h'
  · exact inf_le_right.trans (x.le_widen y i _ h' h)
  let a : (w.set i s hs).Slice w :=
    ⟨i,0,s,le_rfl,h',by simp,fun _ hj => w.set_other _ _ hj⟩
  have l := (B.lift_le_iff a _ _).mpr h
  rw [x.lift _ rfl,y.lift _ rfl,(B.fits a).top] at l
  exact l.trans inf_le_right

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [T2Space K]
    {S : Site K} [HasRoll] (E : Engine S)
    {I ι : Type} [Fintype I] {U : UFrame ι} [U.CI] {V : ι → Tray K I}

def chartPool (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [T2Space K] : Pool K :=
  Pool.exists_pool.some

abbrev pairLab := E.main (chartPool K) Bool

def twin {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Shape Bool :=
  ⟨fun | false => s | true => t, fun | false => hs | true => ht⟩

def Fills (F : Light K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Prop :=
  (E.pairLab.test false true F).ker (twin hs ht) = ⊤

variable {i j : I}

private lemma lift_loss {κ : Type} {P : UFrame κ} [P.CI] {W : κ → Tray K I}
    (p : Supplement U V P W) (c : Catalog U V) (d : Catalog P W)
    (ne : i ≠ j) (F : Light K) (w : Shape I) :
    rk (((E.catalogLab c).test i j F).ker w) = rk (((E.catalogLab d).test i j F).ker w) := by
  obtain ⟨f⟩ := p.cinema E w
  let a := c i j F.ray
  have e := (Play.test (E := E) _ _ _ (p.up a) (fun h => absurd h ne)).kernel d
  rw [Light.ray_val] at e
  change rk (((E.test a).act w).pre ⊥) = rk ((((E.catalogLab d).test i j F).kerMark).val w)
  rw [← f.rank,f.pre,map_bot,← e]
  rfl

lemma same_rank {κ : Type} {P : UFrame κ} [P.CI] {W : κ → Tray K I}
    (c : Catalog U V) (d : Catalog P W)
    (ne : i ≠ j) (F : Light K) (w : Shape I) :
    rk (((E.catalogLab c).test i j F).ker w) = rk (((E.catalogLab d).test i j F).ker w) := by
  let R := U.prod P
  let b (n : ι × κ) := (V n.1).sum (W n.2)
  let p : Supplement U V R b := ⟨U.prodFst P,fun _ => Tray.left ..⟩
  let q : Supplement P W R b := ⟨U.prodSnd P,fun _ => Tray.right ..⟩
  let cd : Catalog R b := fun i j r => p.up (c i j r)
  exact (E.lift_loss p c cd ne F w).trans (E.lift_loss q d cd ne F w).symm

omit [HasRoll] in
private lemma full_iff {w : Shape I} {b : Brick w} (x : b.L) : x = ⊤ ↔ w.vol ≤ rk x := by
  rw [← b.rk_top]
  exact Iff.intro (fun h => (congrArg rk h).ge) (eq_of_le_of_rk_ge le_top)

lemma full_catalog (c : Catalog U V) (ne : i ≠ j) (F : Light K) (w : Shape I) :
    ((E.catalogLab c).test i j F).ker w = ⊤ ↔ E.Fills F (w.pos i) (w.pos j) := by
  let P := chartPool K
  let M := P.base 0
  rw [full_iff,E.same_rank c (M.catalog I) ne,← full_iff]
  let f : Bool ↪ I :=
    ⟨fun | false => i | true => j, by rintro (_|_) (_|_) <;> simp [ne,ne.symm]⟩
  have hw : ∀ a, w (f a) = twin (w.pos i) (w.pos j) a
    | false => rfl
    | true => rfl
  have up {x y} : E.up M hw x ≤ E.up M hw y ↔ x ≤ y :=
    Film.mono_pad ..
  rw [Fills,← top_le_iff,← top_le_iff,← up,map_top,Action.ker,Action.ker,up_pre,map_bot]
  rfl

/-- Named slit. As usual we read in a catalog. -/
abbrev shutter (c : Catalog U V) (i j : I) (F : Light K) :
    (E.street U V).Mark :=
  ((E.catalogLab c).test i j F).kerMark

lemma shutter_slit (c : Catalog U V) (i j : I) (F : Light K) :
    E.IsSlit i j F (E.shutter c i j F) :=
  E.catalog_isSlit c i j F

lemma contains_iff (c : Catalog U V) (ne : i ≠ j) (F : Light K)
    {s t} (hs : 0 < s) (ht : 0 < t) :
    (E.street U V).axis i s ⊓ (E.street U V).axis j t ≤ E.shutter c i j F ↔ E.Fills F hs ht := by
  have key (w : Shape I) :
      ⊤ ≤ (E.shutter c i j F).val ((w.set i s hs).set j t ht) ↔ E.Fills F hs ht := by
    trans E.Fills F ((w.set i s hs).set j t ht |>.pos i)
      ((w.set i s hs).set j t ht |>.pos j)
    · exact top_le_iff.trans (E.full_catalog c ne F _)
    · simp [Shape.set_other _ _ _ ne]
  constructor
  · intro h
    let w : Shape I := ⟨fun _ => 1,fun _ => zero_lt_one⟩
    rw [← key w]
    apply le_trans _ (h _)
    rw [Mark.inf_val,axis_val,axis_val,Frame.axis_top,Frame.axis_top,inf_top_eq]
    · simp
    · simp [Shape.set_other _ _ _ ne]
  · intro h w
    apply Mark.clip hs
    simpa only [inf_top_eq] using
      (Mark.clip (x := ⊤) ht _ ((key w).mpr h))

end Engine
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
