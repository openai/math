module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Break
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Tensor and plugging operations
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}
variable {p q r p' q' r' : D.C}

/-- Shuffle to collect carries after tensor. -/
def align (p r q s : D.C) :
    IsoA ((p ⊗ₒ r) ⊗ₒ (q ⊗ₒ s)) ((p ⊗ₒ q) ⊗ₒ (r ⊗ₒ s)) :=
  let swap := (tAssoc r q s).symm.trans
    (((tBraid r q).tensor (.refl s)).trans (tAssoc q r s))
  (tAssoc p r _).trans
    (((IsoA.refl p).tensor swap).trans (tAssoc p q _).symm)

lemma side_post₁ (f : Mor p p') (x : Out M p) (y : Out M q) :
    side (post f x) y = post (f ▷ₐ q) (side x y) := by
  simpa only [post_id] using side_post f (aid q) x y

lemma side_post₂ (g : Mor q q') (x : Out M p) (y : Out M q) :
    side x (post g y) = post (p ◁ₐ g) (side x y) := by
  simpa only [post_id] using side_post (aid p) g x y

lemma pair_pre₁ (f : Mor p p') (x : In p') (y : In q) :
    pair (pre f x) y = pre (f ▷ₐ q) (pair x y) := by
  simpa only [pre_id] using pair_pre f (aid q) x y

lemma pair_pre₂ (g : Mor q q') (x : In p) (y : In q') :
    pair x (pre g y) = pre (p ◁ₐ g) (pair x y) := by
  simpa only [pre_id] using pair_pre (aid p) g x y

lemma post_eq {f g : Mor p q} {x : Out M p} (h : f = g) : post f x = post g x := by rw [h]
lemma pre_eq {f g : Mor p q} {y : In q} (h : f = g) : pre f y = pre g y := by rw [h]

def weave₀ (a b : Atom M) : Break M :=
  box (post (align a.p a.r b.p b.r).hom (side a.x b.x))
    (pre (align a.q a.r b.q b.r).inv (pair a.y b.y))

lemma weave_rules₁ (b : Atom M) : Rules (fun a => weave₀ a b) where
  fst := by intros; simp [weave₀]
  snd := by intros; simp [weave₀]
  slide := by
    intro _ _ _ _ _ _ i j k hi hj x y
    simp only [weave₀, side_post₁, pair_pre₁]
    apply changeBox (hi.t (enter b.p)) (hj.t (exit b.q)) (k ▷ₐ b.r)
    · simp only [post_post]
      apply post_eq
      simp only [align]
      strings
    · simp only [pre_pre]
      apply pre_eq
      simp only [align]
      strings

lemma weave_rules₂ (a : Atom M) : Rules (weave₀ a) where
  fst := by intros; simp [weave₀]
  snd := by intros; simp [weave₀]
  slide := by
    intro _ _ _ _ _ _ i j k hi hj x y
    simp only [weave₀, side_post₂, pair_pre₂]
    apply changeBox ((enter a.p).t hi) ((exit a.q).t hj) (a.r ◁ₐ k)
    · simp only [post_post]
      apply post_eq
      simp only [align]
      strings
    · simp only [pre_pre]
      apply pre_eq
      simp only [align]
      strings

def weave : Break M →ₗ[O] Break M →ₗ[O] Break M :=
  lift₂ weave₀ weave_rules₁ weave_rules₂

lemma weave_box (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r))
    (u : Out M (p' ⊗ₒ r')) (v : In (q' ⊗ₒ r')) :
    weave (box x y) (box u v) =
      box (post (align p r p' r').hom (side x u))
        (pre (align q r q' r').inv (pair y v)) := by
  rw [weave,lift₂_box]; rfl

abbrev Opt (D : Deck A) := Break (reg D)

/-- A break in the regular arrow-module acts as an optic inserted at
a break. The optic inputs are open, restricted to legs of the acted-on
generator via `see` and `peek`. -/
def plug₀ (a : Atom (reg D)) (b : Atom M) : Break M :=
  box
    (post (see a.x b.p ▷ₐ b.r ≫ₐ (tAssoc ..).hom) b.x)
    (pre ((tAssoc ..).inv ≫ₐ peek a.y b.q ▷ₐ b.r) b.y)

lemma box_first {x u v : Out M (p ⊗ₒ r)} {c : O} {y : In (q ⊗ₒ r)}
    (h : x = c • u + v) : box x y = c • box u y + box v y := by
  simp [h]

lemma box_second {x : Out M (p ⊗ₒ r)} {c : O} {y u v : In (q ⊗ₒ r)}
    (h : y = c • u + v) : box x y = c • box x u + box x v := by
  simp [h]

lemma plug_rules₁ (b : Atom M) : Rules (fun a => plug₀ a b) where
  fst := by
    intros
    simp only [plug₀]
    apply box_first
    apply Subtype.ext
    simp [post_val,D.seq,D.map,see_val,
      mul_add,add_mul,smul_mul_assoc,mul_smul_comm]
  snd := by
    intros
    simp only [plug₀]
    apply box_second
    apply Subtype.ext
    simp [pre_val,D.seq,D.map,peek_val,mul_add,add_mul,smul_mul_assoc,mul_smul_comm]
  slide := by
    intro _ _ _ _ _ _ i j k hi hj x y
    simp only [plug₀,see_post,peek_pre]
    apply changeBox hi hj (k ▷ₐ b.r)
    · rw [post_post]; apply post_eq; strings
    · rw [pre_pre]; apply pre_eq; strings

lemma plug_rules₂ (a : Atom (reg D)) : Rules (plug₀ (M:=M) a) where
  fst := by intros; simp [plug₀]
  snd := by intros; simp [plug₀]
  slide := by
    intro _ _ _ _ _ _ i j k hi hj x y
    simp only [plug₀]
    apply shift (a.r ◁ₐ k)
    · rw [post_post,post_post,hi.see]
      apply post_eq
      strings
    · rw [pre_pre,pre_pre,hj.peek]
      apply pre_eq
      strings

def plug : Opt D →ₗ[O] Break M →ₗ[O] Break M :=
  lift₂ plug₀ plug_rules₁ plug_rules₂

lemma plug_box (x : Out (reg D) (p ⊗ₒ r)) (y : In (q ⊗ₒ r))
    (u : Out M (p' ⊗ₒ r')) (v : In (q' ⊗ₒ r')) :
    plug (box x y) (box u v) =
      box (post (see x p' ▷ₐ r' ≫ₐ (tAssoc ..).hom) u)
        (pre ((tAssoc ..).inv ≫ₐ peek y q' ▷ₐ r') v) := by
  rw [plug,lift₂_box]; rfl

theorem plug_plug (a b : Opt D) (z : Break M) :
    plug (plug a b) z = plug a (plug b z) := by
  refine atom a (fun _ _ r _ _ => atom b (fun _ _ s _ _ => atom z (fun _ _ t _ _ => ?_)))
  simp only [plug_box,see_post,peek_pre,post_post,pre_pre]
  apply shift (tAssoc r s t).hom
  · rw [post_post]; apply post_eq; strings
  · rw [pre_pre]; apply pre_eq; strings

theorem plug_weave (a b : Opt D) (z w : Break M) :
    plug (weave a b) (weave z w) = weave (plug a z) (plug b w) := by
  refine atom a (fun _ _ r _ _ => atom b (fun _ _ s _ _ =>
    atom z (fun _ _ t _ _ => atom w (fun _ _ u _ _ => ?_))))
  simp only [weave_box,plug_box,see_post,peek_pre,see_side,peek_pair,
    side_post,pair_pre,post_post,pre_pre]
  apply shift (align r s t u).hom
  · rw [post_post]
    apply post_eq
    simp only [align]
    strings
  · rw [pre_pre]
    apply pre_eq
    simp only [align]
    strings

/-! Unit carries -/

def flat : Out M p →ₗ[O] In q →ₗ[O] Break M :=
  box.compl₁₂ (post (tRUnit p).inv) (pre (tRUnit q).hom)

lemma weave_flat (x : Out M p) (y : In q) (u : Out M p') (v : In q') :
    weave (flat x y) (flat u v) = flat (side x u) (pair y v) := by
  simp only [flat, LinearMap.compl₁₂_apply,weave_box,side_post,pair_pre,post_post,pre_pre]
  apply shift (tLUnit (tUnit D.C)).hom
  · rw [post_post]
    apply post_eq
    simp only [align]
    strings
  · rw [pre_pre]
    apply pre_eq
    simp only [align]
    strings

lemma plug_flat_box (x : Out (reg D) p) (y : In q)
    (u : Out M (p' ⊗ₒ r)) (v : In (q' ⊗ₒ r)) :
    plug (flat x y) (box u v) =
      box (post (see x p' ▷ₐ r) u) (pre (peek y q' ▷ₐ r) v) := by
  simp only [flat,LinearMap.compl₁₂_apply,plug_box,see_post,peek_pre]
  apply shift (tLUnit r).hom
  · rw [post_post]; apply post_eq; strings
  · rw [pre_pre]; apply pre_eq; strings

lemma plug_box_flat (x : Out (reg D) (p ⊗ₒ r)) (y : In (q ⊗ₒ r))
    (u : Out M p') (v : In q') :
    plug (box x y) (flat u v) =
      box (post (see x p') u) (pre (peek y q') v) := by
  simp only [flat,LinearMap.compl₁₂_apply,plug_box,post_post,pre_pre]
  apply shift (tRUnit r).hom
  · rw [post_post]; apply post_eq; strings
  · rw [pre_pre]; apply pre_eq; strings

lemma plug_flat_flat (x : Out (reg D) p) (y : In q)
    (u : Out M p') (v : In q') :
    plug (flat x y) (flat u v) = flat (post (see x p') u) (pre (peek y q') v) := by
  rw [flat,LinearMap.compl₁₂_apply,plug_box_flat,see_post,peek_pre,
    flat,LinearMap.compl₁₂_apply,post_post,pre_pre]

lemma flat_enter {i : Mor p p'} (hi : Enter i) (x : Out M p) (y : In q) :
    flat x y = flat (post i x) y := by
  simp only [flat,LinearMap.compl₁₂_apply,post_post]
  apply changeBox hi (exit q) (aid (tUnit D.C))
  · rw [post_post]; apply post_eq; strings
  · rw [tMap_aid,pre_id]

lemma flat_exit {j : Mor q' q} (hj : Exit j) (x : Out M p) (y : In q) :
    flat x y = flat x (pre j y) := by
  symm
  simp only [flat,LinearMap.compl₁₂_apply,pre_pre]
  apply changeBox (enter p) hj (aid (tUnit D.C))
  · rw [tMap_aid,post_id]
  · rw [pre_pre]; apply pre_eq; strings
