module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Weave

/-!
# The expanded web

We assemble the expanded web for any compatible choice of origin,
not necessarily a product one. Points are page points with the
simultaneous invariance. The geometry is induced, with a change of
origin (subtract a constant from length).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ
open Exp
variable [Copies F] {D : τ → Slots}
variable {X Y Z U : Exp.frame F D}
local notation "𝓔" => Exp.frame F D

variable [Full F]

structure Pivot (W : Web 𝓡) [LooseData W] (D : τ → Slots) where
  tip (X : Exp.frame F D) : W (face X)
  plain_tip (A : F) : tip (plain D A) = 0
  mirror_tip {X Y : Exp.frame F D} (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) :
    mirror g h ▷ᵍ tip X = tip Y
  weave_tip (X Y : Exp.frame F D) :
    (weave X Y).run (tip X ⊗ᵍ tip Y) = tip (X ▣ Y)

namespace Pivot

variable {W : Web (Mark.frame F τ)} [Lat W] [Loose W]

structure Point (p : Pivot W D) (X : 𝓔) where
  showAt : W (face X)
  still : Still X showAt

variable {p : Pivot W D}
open Point

lemma ext {x y : Point p X} (h : x.showAt = y.showAt) : x = y := by
  cases x; cases y; congr

lemma inj : Function.Injective (showAt : Point p X → _) := fun _ _ => ext

instance : Zero (Point p X) :=
  ⟨⟨p.tip X, fun _ => p.mirror_tip _ _⟩⟩

instance : MetricSpace (Point p X) :=
  MetricSpace.induced showAt inj inferInstance

lemma isometry : Isometry (showAt : Point p X → _) :=
  Isometry.of_dist_eq (fun _ _ => rfl)

lemma range : Set.range (showAt : Point p X → _) = {x | Still X x} :=
  Set.ext fun y => ⟨by rintro ⟨x,rfl⟩; exact x.still, fun h => ⟨⟨y,h⟩,rfl⟩⟩

instance : Cat (Point p X) where
  comparison := OAI.NumberTheory.Transcendence.Schanuel.CAT.Geoconvex.of_range
    (by rw [range]; exact fun _ h _ j => Still.chord_closed h j) isometry
  complete := isometry.isUniformInducing.completeSpace
    (by rw [range]; exact (isClosed_still X).isComplete)

instance : LE (Point p X) := ⟨fun x y => x.showAt ≤ y.showAt⟩
instance : LT (Point p X) := ⟨fun x y => x.showAt < y.showAt⟩
instance : Min (Point p X) := ⟨fun x y => ⟨_, x.still.inf y.still⟩⟩
instance : Max (Point p X) := ⟨fun x y => ⟨_, x.still.sup y.still⟩⟩
instance : Lattice (Point p X) :=
  Function.Injective.lattice showAt inj (by intros; rfl) (by intros; rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Shift (Point p X) :=
  ⟨fun x t => ⟨_, x.still.shift_closed t⟩, rate (W (face X))⟩

instance : Len (Point p X) := ⟨fun x => len x.showAt - len (p.tip X)⟩

lemma length (x : Point p X) : len x = len x.showAt - len (p.tip X) := rfl

lemma diff (x y : Point p X) : len x - len y = len x.showAt - len y.showAt :=
  sub_sub_sub_cancel_right _ _ _

lemma sum_length (x y : Point p X) :
    len x + len y = (len x.showAt + len y.showAt) - (len (p.tip X) + len (p.tip X)) :=
  sub_add_sub_comm ..

instance : WBT (Point p X) where
  len_mono {x y} h := sub_le_sub_right (ValLat.len_mono (show x.showAt ≤ y.showAt from h)) _
  len_val x y := by
    rw [sum_length, sum_length]
    exact congrArg (· - _) (ValLat.len_val x.showAt y.showAt)
  rate_nonneg := rate_nonneg (X := W (face X))
  shift_zero x := ext (shift_zero x.showAt)
  shift_shift x := fun _ _ => ext (shift_shift x.showAt ..)
  len_zero := sub_self (len (p.tip X))
  len_shift x t := by
    rw [← sub_eq_iff_eq_add', diff]
    exact sub_eq_iff_eq_add'.mpr (len_shift x.showAt t)
  shift_mono t {x y} h := shift_mono t (show x.showAt ≤ y.showAt from h)
  monotone_shift x _ _ h := monotone_shift x.showAt h
  dist_sq_shift x y t := by
    rw [diff]
    exact dist_sq_shift x.showAt y.showAt t
  dist_sq_sort x y z w := dist_sq_sort x.showAt y.showAt z.showAt w.showAt

def act (g : X ⟶ᵍ Y) (x : Point p X) : Point p Y :=
  ⟨mirror g (pick g) ▷ᵍ x.showAt,
    ((fits_mirror g (pick g)).travel x.showAt).still x.still.regular⟩

def ten (x : Point p X) (y : Point p Y) : Point p (X ▣ Y) :=
  ⟨(weave X Y).run (x.showAt ⊗ᵍ y.showAt),
    ((routes_weave X Y).travel _).still (x.still.regular.zip y.still.regular)⟩

lemma via_act (g : X ⟶ᵍ Y) (x : Point p X) :
    Travel (page X) (page Y) g x.showAt (act g x).showAt :=
  (fits_mirror g (pick g)).travel x.showAt

lemma via_ten (x : Point p X) (y : Point p Y) :
    Travel ((page X).zip (page Y)) (page (X ▣ Y)) ((𝓔).id _)
      (x.showAt ⊗ᵍ y.showAt) (ten x y).showAt :=
  (routes_weave X Y).travel _

lemma via_id (x : Point p X) :
    Travel (page X) (page X) ((𝓔).id _) x.showAt x.showAt :=
  Travel.refl ..

lemma act_swap (x : Point p X) (y : Point p Y) :
    act ((𝓔).swap ..) (ten x y) = ten y x :=
  ext <| Travel.unique
    ((via_ten x y).thenGate (via_act ((𝓔).swap ..) (ten x y)))
    (x.still.regular.zip y.still.regular)
    ((Travel.swap _ _ _ _).post (via_ten y x))

lemma act_assoc (x : Point p X) (y : Point p Y) (z : Point p Z) :
    act ((𝓔).assoc ..) (ten (ten x y) z) = ten x (ten y z) :=
  ext <| Travel.unique
    ((((via_ten x y).par_id (via_id z)).post (via_ten ..)).thenGate
      (via_act ((𝓔).assoc ..) _))
    ((x.still.regular.zip y.still.regular).zip z.still.regular)
    (((Travel.assoc _ _ _ _ _ _).post ((via_id x).par_id (via_ten y z))).post (via_ten ..))

lemma act_unit (x : Point p X) :
    act ((𝓔).unitor X) (ten x 0) = x := by
  let u : Point p (𝓔).unit := 0
  apply ext
  apply ((via_ten x u).thenGate (via_act ((𝓔).unitor X) _)).unique
    (x.still.regular.zip u.still.regular)
  have h : u.showAt = 0 := p.plain_tip _
  rw [h]
  have t := (fits_unitor X).travel (x.showAt ⊗ᵍ 0)
  rw (transparency := .instances) [W.act_unitor] at t
  exact t

lemma act_par (x : Point p X) (y : Point p Y) (g : X ⟶ᵍ Z) (h : Y ⟶ᵍ U) :
    act (g ⊠ᵍ h) (ten x y) = ten (act g x) (act h y) :=
  ext <| Travel.unique
    ((via_ten x y).thenGate (via_act (g ⊠ᵍ h) _))
    (x.still.regular.zip y.still.regular)
    (((via_act g x).par (via_act h y)).post (via_ten ..))

lemma dist_ten (x x' : Point p X) (y y' : Point p Y) :
    dist (ten x y) (ten x' y') = dist (x.showAt ⊗ᵍ y.showAt) (x'.showAt ⊗ᵍ y'.showAt) :=
  (weave X Y).dist_run ..

/-- Expanded web. -/
@[instance_reducible] def web (p : Pivot W D) : Web 𝓔 where
  Pt := Point p
  act := act
  ten := ten
  act_id x := ext <| (via_act _ x).unique x.still.regular (via_id x)
  act_seq g h x := ext <| (via_act (g ≫ᵍ h) x).unique x.still.regular
    ((via_act g x).trans (via_act h _))
  act_par g h x y := act_par x y g h
  act_swap := act_swap
  act_assoc := act_assoc
  act_unitor := act_unit
  act_zero g := ext (p.mirror_tip g (pick g))
  ten_zero X Y := ext (p.weave_tip X Y)
  dist_act g x y := W.dist_act (mirror g (pick g)) x.showAt y.showAt
  dist_ten_r x x' y := (dist_ten x x' y y).trans (W.dist_ten_r ..)

abbrev display (x : p.web X) : W (face X) := showAt x

instance : CompleteCat p.web where
  comparison X := Cat.comparison (X := Point p X)
  complete X := Cat.complete (X := Point p X)

lemma inf_ten (x y : Point p X) (z : Point p Y) :
    ten (x ⊓ y) z = ten x z ⊓ ten y z :=
  ext <| (congrArg (weave X Y).run (Lat.inf_ten x.showAt y.showAt z.showAt)).trans
    (Wire.run_inf ..)

lemma sup_ten (x y : Point p X) (z : Point p Y) :
    ten (x ⊔ y) z = ten x z ⊔ ten y z :=
  ext <| (congrArg (weave X Y).run (Lat.sup_ten x.showAt y.showAt z.showAt)).trans
    (Wire.run_sup ..)

lemma shift_ten (x : Point p X) (s : ℝ) (z : Point p Y) :
    ten (shift x s) z = shift (ten x z) s :=
  ext <| (congrArg (weave X Y).run (Lat.shift_ten x.showAt s z.showAt)).trans
    (Wire.run_shift ..)

instance : Lat p.web where
  kit X := LatKit.of (Point p X)
  rate_one X := Lat.rate_one (W := W) (face X)
  act_inf g x y := ext <| Lat.act_inf (mirror g (pick g)) (display x) (display y)
  act_shift g x s := ext <| Lat.act_shift (mirror g (pick g)) (display x) s
  inf_ten := inf_ten
  sup_ten := sup_ten
  shift_ten := shift_ten

omit [Copies F] [Full F] in
lemma center_dist {V : Web F} [Lat V] [TrivialCenter V]
    {A : F} (x y : V A) (e : len x = len y) :
    dist (x ⊗ᵍ x) (y ⊗ᵍ y) ^ 2 = 2 * dist x y ^ 2 := by
  let z (a : V A) := shift a (-len y)
  have h (a : V A) (h : len a = len y) : Center (z a) := by
    apply TrivialCenter.center
    simp [z, len_shift, Lat.rate_one, h]
  have t := (h x e).dist_sq_ten (h y rfl) x y
  simpa [z, Lat.shift_ten, two_mul] using t

lemma center_point [TrivialCenter W] (x : Point p X) (h : len x = 0) :
    dist (ten x x) 0 ^ 2 = 2 * dist x 0 ^ 2 := by
  have e : ten (0 : Point p X) (0 : Point p X) = 0 :=
    p.web.ten_zero X X
  rw [← e, dist_ten]
  exact center_dist x.showAt (p.tip X) (sub_eq_zero.mp h)

instance [TrivialCenter W] : TrivialCenter p.web where
  center := center_point

lemma display_inj : Function.Injective (display : p.web X → _) := inj

lemma display_zero : display (0 : p.web X) = p.tip X := rfl

lemma display_length (x : p.web X) : len x = len (display x) - len (p.tip X) := rfl

lemma display_act {g : X ⟶ᵍ Y} {a : face X ⟶ᵍ face Y}
    (e : Fits (page X) (page Y) g a) (x : p.web X) :
    display (g ▷ᵍ x) = a ▷ᵍ display x :=
  (via_act g x).unique (Point.still x).regular (e.travel _)

lemma display_ten (x : p.web X) (y : p.web Y) :
    display (x ⊗ᵍ y) = (weave X Y).run (display x ⊗ᵍ display y) := rfl

lemma display_surj (X : 𝓔) [Subsingleton X.lay.idx] :
    Function.Surjective (display : p.web X → _) :=
  fun y => ⟨⟨y, still_all y⟩, rfl⟩

variable {A B : F}

def up (p : Pivot W D) (x : base W A) : p.web (plain D A) :=
  ⟨raw x, still_plain D _⟩

lemma up_zero : p.up (0 : base W A) = 0 :=
  ext (p.plain_tip A).symm

lemma up_length (x : base W A) : len (p.up x) = len x := by
  rw [display_length, p.plain_tip, len_zero, sub_zero]
  rfl

lemma up_act (x : base W A) (g : A ⟶ᵍ B) :
    p.up (g ▷ᵍ x) = plainGate D g ▷ᵍ p.up x :=
  display_inj (display_act (fits_plain D g) (p.up x)).symm

lemma display_paste (x : base W A) (y : p.web X) :
    display (p.up x ⊗ᵍ y) = paste x (display y) :=
  (via_ten (p.up x) y).unique
    ((Point.still (p.up x)).regular.zip (Point.still y).regular)
    ((fits_paste A X).travel (display (p.up x) ⊗ᵍ display y))

lemma up_ten (x : base W A) (y : base W B) :
    p.up (x ⊗ᵍ y) = p.up x ⊗ᵍ p.up y :=
  display_inj (display_paste x (p.up y)).symm

/-- Physical formula for tensoring with a spectator on the right of an array. -/
lemma display_assoc (I : Slots)
    (x : p.web ((𝓔).copy I ▣ X)) (y : p.web Y) :
    display ((𝓔).assoc _ _ _ ▷ᵍ (x ⊗ᵍ y)) =
      ((weave X Y).lift I).run (arrayAssoc I (face X) (face Y) ▷ᵍ
        (display x ⊗ᵍ display y)) :=
  ((via_ten x y).thenGate (via_act ((𝓔).assoc ..) _)).unique
    ((Point.still x).regular.zip (Point.still y).regular)
    (array_travel ..)

end Pivot
end OAI.NumberTheory.BSD.RADCOM.Enlarge
