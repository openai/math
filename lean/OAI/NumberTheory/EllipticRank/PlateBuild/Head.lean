module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Funnel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

section
variable {U V W : (on h X A).Sub}

lemma inc_inf (u : p.Tight U) (v : p.Tight V) (w : p.Tight W) (i : V ≤ W) :
    p.length (U ⊓ W) - p.length (U ⊓ V) ≤ p.length W - p.length V := by
  linarith only [p.length_modular u w,p.length_modular u v,
    p.length_mono (p.tight_sup u v) (p.tight_sup u w) (sup_le_sup_left i _)]

lemma eq_pre (f : Arr B A) (u : p.Tight U) :
    p.length ((run h X f).preimage U) =
      p.length (run h X f).ker + p.length ((run h X f).range ⊓ U) := by
  have g := p.length_split f (p.tight_preimage f u)
  rw [inf_eq_right.mpr ((run h X f).ker_le_preimage U),Hom.image_preimage] at g
  exact g.symm

/-- Preimage contracts increments of tight length. -/
lemma inc_pre (f : Arr B A) (v : p.Tight V) (w : p.Tight W) (i : V ≤ W) :
    p.length ((run h X f).preimage W) - p.length ((run h X f).preimage V) ≤ p.length W - p.length V := by
  rw [eq_pre f w,eq_pre f v,add_sub_add_left_eq_sub]
  exact inc_inf (p.tight_image _ (p.tight_top _)) v w i

end

def rank (p : Plate h X) {A : Wire D} (U : (on h X A).Sub) (_ : p.Tight U) := p.length U

@[legal] lemma legal_rank : Legal (@rank D G kx C h X p) := p.legal_length

variable (l : Line R)

/-- Cost on line: loss of length from imposing constraints. -/
def height (g : File p) : D.R :=
  p.length (A := R) ⊤ - p.length (sol l g)

/-- Read possible outputs. -/
def reach (g : File p) (x : Sigil p A) : (on h X A).Sub :=
  (scan l x).image (sol l g)

@[legal] lemma legal_height : Legal (@height D G kx C h X p) :=
  show Legal (fun (R : Wire D) (l : Line R) (g : File p) =>
    rank _ _ (p.tight_top R) - rank _ _ (tight_sol l g)) from by legal

@[legal] lemma legal_reach : Legal (@reach D G kx C h X p) := by unfold reach; legal

lemma tight_reach (g : File p) (x : Sigil p A) : p.Tight (reach l g x) :=
  p.tight_image _ (tight_sol ..)

lemma height_transport (m : Line T) (g k : File p) (f : Arr R T)
    (e : sol l g = (run h X f).preimage (sol m k)) :
    height l g ≤ height m k := by
  simpa [height,e] using inc_pre f (tight_sol m k) (p.tight_top _) le_top

lemma reach_transport (m : Line T) (g k : File p) (f : Arr R T) (x y : Sigil p A)
    (e : sol l g = (run h X f).preimage (sol m k))
    (n : scan l x = (scan m y).comp (run h X f)) :
    reach l g x ≤ reach m k y := by
  rw [reach,reach,n,e,Hom.image_comp]
  exact Hom.image_mono _ (Hom.image_le.mpr le_rfl)

/-- Cost on an ample list (maximum over lines). -/
def price (g : File p) := height (line (spine g)) g

/-- Scope of expression on solutions (also maximum). -/
def scope (g : File p) (x : Sigil p A) := reach (line (spine g ⊔ keysOf x)) g x

@[legal] lemma legal_price : Legal (@price D G kx C h X p) := by unfold price; legal

@[legal] lemma legal_scope : Legal (@scope D G kx C h X p) := by unfold scope; legal

lemma tight_scope (g : File p) (x : Sigil p A) : p.Tight (scope g x) := tight_reach ..

variable {g : File p} {x : Sigil p A} {t : Rack D}

lemma height_amplify (s : spine g ≤ t) : height l g ≤ height (line t) g :=
  height_transport _ _ _ _ _ (sol_insert l s)

lemma height_le : height l g ≤ price g := height_amplify l le_rfl

lemma price_at (s : spine g ≤ t) : price g = height (line t) g :=
  le_antisymm (height_amplify _ s) (height_le _)

lemma reach_amplify (s : spine g ≤ t) (q : keysOf x ≤ t) :
    reach l g x ≤ reach (line t) g x :=
  reach_transport _ _ _ _ _ _ _ (sol_insert l s) (scan_insert l _ q)

lemma reach_le : reach l g x ≤ scope g x := reach_amplify l le_sup_left le_sup_right

lemma scope_at (s : spine g ≤ t) (q : keysOf x ≤ t) :
    scope g x = reach (line t) g x :=
  le_antisymm (reach_amplify _ s q) (reach_le _)

lemma price_null : price (nullFile p) = 0 := by
  simp [price,height,sol_null]

lemma price_le {k : File p}
    (s : ∀ {R : Wire D} (l : Line R), sol l k ≤ sol l g) : price g ≤ price k :=
  (sub_le_sub_left (p.length_mono (tight_sol _ k) (tight_sol _ g) (s (line (spine g)))) _).trans (height_le _)

lemma price_mono : Monotone (@price D G kx C h X p) :=
  fun _ _ e => price_le (fun _ => sol_anti _ e)

lemma price_merge (g k : File p) : price (merge g k) ≤ price g + price k := by
  let l := line (spine (merge g k))
  refine le_trans ?_ (add_le_add (height_le l) (height_le l))
  rw [price]
  change height l (merge g k) ≤ _
  simp only [height,sol_merge]
  linarith only [p.length_modular (tight_sol l g) (tight_sol l k),
    p.length_mono (p.tight_sup (tight_sol l g) (tight_sol l k)) (p.tight_top _) le_top]

/-- Testing a whole output charges exactly the length reached. -/
lemma price_width (g : File p) (c : Safe p) (x : Sigil p A) {d}
    (e : see (eye A) d x.val = c.val) :
    price (merge g (unit c)) = price g + p.length (scope g x) := by
  let k := merge g (unit c)
  let t := spine k ⊔ (spine g ⊔ keysOf x)
  have s : spine g ≤ t := le_sup_of_le_right le_sup_left
  have q : keysOf x ≤ t := le_sup_of_le_right le_sup_right

  rw [scope_at s q,price_at s,
    price_at (show spine (merge g (unit c)) ≤ t from le_sup_left),
    height,height,sol_merge,sol_unit,test_eq _ _ _ e,body_eye]
  let l := line t
  have h : p.length (sol l g ⊓ (scan l x).preimage ⊥) + p.length (reach l g x) =
      p.length (sol l g) := p.length_split (form l x) (tight_sol ..)
  rw [←h]
  abel

lemma scope_via (g : File p) (x : Sigil p A) (f : Arr A B) :
    scope g (via f x) = (run h X f).image (scope g x) := by
  let t := spine g ⊔ (keysOf x ⊔ keysOf (via f x))
  have s : spine g ≤ t := le_sup_left
  have a : keysOf x ≤ t := le_sup_of_le_right le_sup_left
  have b : keysOf (via f x) ≤ t := le_sup_of_le_right le_sup_right
  rw [scope_at s b,scope_at s a,reach,reach,scan_via,Hom.image_comp]

end OAI.NumberTheory.EllipticRank.PlateBuild
