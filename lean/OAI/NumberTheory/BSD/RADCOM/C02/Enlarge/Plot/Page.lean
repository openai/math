module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Travel
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Core

/-!
# Full display and gate action

The `page` plot at a logical register contains all tokens.

Any logical gate with chosen layout permutation is realized by the
`mirror` on these displays, lifting to a spine permutation in core
coordinates.

`Still` points in physical pages are points of the expanded web:
these are invariant under physical permutations representing the
identity logical gate.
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

variable {ω : F.Ω}

/-- Page row corresponding to key and seed word. -/
def line {X : 𝓔} (k : Key X X.lay ω) (w : Words D X.lay) :
    F.L (face X).1 ω :=
  X.place ω (X.index ω k, w)

def lines (X : 𝓔) (ω : F.Ω) : Token X X.lay ω ≃ F.L (face X).1 ω :=
  let e : Token X X.lay ω ≃ Key X X.lay ω × Words D X.lay :=
    ⟨fun x => (x.key,x.word), fun p => ⟨p.1,p.2⟩, fun _ => rfl, fun _ => rfl⟩
  e.trans (((X.index ω).prodCongr (Equiv.refl _)).trans (X.place ω))

def page (X : 𝓔) : Plot X (face X) where
  read {ω} := (lines X ω).symm
  inj e := (lines X _).symm.injective e

lemma page_read (k : Key X X.lay ω) (w : Words D X.lay) :
    (page X).read (line k w) = ⟨k,w⟩ :=
  (lines X ω).symm_apply_apply ⟨k,w⟩

lemma lines_surj (r : F.L (face X).1 ω) : ∃ k w, line k w = r := by
  obtain ⟨⟨k,w⟩,rfl⟩ := (lines X ω).surjective r
  exact ⟨k,w,rfl⟩

variable {A B : F}

lemma page_plain (D : τ → Slots) (a : F.L A ω) :
    (page (plain D A)).read a = plainToken D a :=
  (lines _ ω).symm_apply_apply (plainToken D a)

lemma page_pre (a : F.L A ω) (r : F.L (face X).1 ω) :
    (page (plain D A ▣ X)).read (F.pack (a,r)) =
      ((page X).read r).pre a := by
  obtain ⟨k,w,rfl⟩ := lines_surj r
  rw [page_read]
  have e := page_read (X := plain D A ▣ X) (ω := ω) (F.pack (a,k.1), k.2) w
  rw [line, index_plain, place_plain] at e
  exact e

lemma page_array (X : 𝓔) (I : Slots) :
    page ((𝓔).copy I ▣ X) = (page X).array I := by
  apply Plot.ext
  intro ω; erw [F.forall_pack]
  intro i r
  erw [Plot.array_read]
  exact page_pre ..

lemma fits_plain (D : τ → Slots) (g : A ⟶ᵍ B) :
    Fits (page (plain D A)) (page (plain D B)) (plainGate D g) (rowOnly g empty) := by
  intro ω r
  rw [page_plain, page_plain]
  exact plain_along ..

lemma fits_front (g : A ⟶ᵍ B) (X : 𝓔) :
    Fits (page (plain D A ▣ X)) (page (plain D B ▣ X))
      (plainGate D g ⊠ᵍ (𝓔).id X) (rowOnly (g ⊠ᵍ F.id X.phys) X.lay) := by
  intro ω; erw [F.forall_pack]
  intro a r
  dsimp only [rowOnly, gate]
  erw [Frame.eval_par, Frame.eval_id, page_pre (X := X) a r,
    page_pre (X := X) (F.eval g ω a) r]
  exact (Along.refl _).pre g a

lemma fits_assoc (A B : F) (X : 𝓔) :
    Fits (page (plain D (A ▣ B) ▣ X)) (page (plain D A ▣ plain D B ▣ X))
      ((𝓔).assoc (plain D A) (plain D B) X)
      (rowOnly (F.assoc A B X.phys) X.lay) := by
  intro ω; erw [F.forall_pack, F.forall_pack]
  intro a b r
  dsimp only [rowOnly, gate]
  erw [Frame.eval_assoc, page_pre, page_pre, page_pre]
  exact Along.pre_assoc _ a b

lemma fits_unitor (X : 𝓔) :
    Fits ((page X).zip (page (plain D F.unit))) (page X)
      ((𝓔).unitor X) ((𝓡).unitor (face X)) := by
  intro ω; erw [F.forall_pack]
  intro r a
  erw [unitor_fst, Frame.eval_unitor, Plot.zip_read, page_plain]
  exact Along.unitor ..

lemma fits_paste (A : F) (X : 𝓔) :
    Fits ((page (plain D A)).zip (page X)) (page (plain D A ▣ X))
      ((𝓔).id _) (bendZip A X.phys X.lay) := by
  intro ω; erw [F.forall_pack]
  intro a r
  dsimp only [bendZip, bend, gate]
  erw [Frame.eval_id, Plot.zip_read, page_plain, page_pre]
  exact Along.left ..

variable [Full F]

/-- Reindex spines. -/
def mirrorRow (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) :
    X.spine ⟶ᵍ Y.spine :=
  realize _ _ fun ω => (X.index ω).symm.trans ((turn g h).trans (Y.index ω))

/-- Physical mirror of a logical gate. -/
def mirror (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) : face X ⟶ᵍ face Y :=
  (fit X)⁻¹ᵍ ≫ᵍ coreGate D (mirrorRow g h) h ≫ᵍ fit Y

lemma mirror_lay (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) :
    (mirror g h).2 = h := rfl

lemma mirrorRow_eval (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) (k : Key X X.lay ω) :
    F.eval (mirrorRow g h) ω (X.index ω k) = Y.index ω (turn g h k) := by
  rw [mirrorRow, eval_realize, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]

lemma fit_line (k : Key X X.lay ω) (w : Words D X.lay) :
    F.eval (fit X).1 ω (stem D (X.index ω k) w) = line k w :=
  fit_eval ..

lemma fit_inv_line (k : Key X X.lay ω) (w : Words D X.lay) :
    F.eval (fit X).1⁻¹ᵍ ω (line k w) = stem D (X.index ω k) w :=
  F.eval_inv_of _ (fit_line k w)

lemma mirror_line (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay)
    (k : Key X X.lay ω) (w : Words D X.lay) :
    F.eval (mirror g h).1 ω (line k w) = line (turn g h k) (carry D h w) := by
  rw [mirror, seq_fst, seq_fst, inv_fst, Frame.eval_seq, Frame.eval_seq, fit_inv_line,
    coreGate_eval, mirrorRow_eval, fit_line]

lemma fits_mirror (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) :
    Fits (page X) (page Y) g (mirror g h) := by
  intro ω r
  obtain ⟨k,w,rfl⟩ := lines_surj r
  rw [mirror_line, page_read, page_read, mirror_lay]
  exact along_turn ..

lemma mirror_unique {g : X ⟶ᵍ Y} {a : face X ⟶ᵍ face Y} {h : Hom X.lay Y.lay}
    (e : Fits (page X) (page Y) g a) (eh : a.2 = h) :
    mirror g h = a := by
  subst h
  refine Prod.ext (F.faithful ?_) (mirror_lay ..)
  intro ω r
  exact (page Y).inj ((fits_mirror g a.2 ω r).uniq (e ω r))

lemma mirror_id (X : 𝓔) :
    mirror ((𝓔).id X) (.refl _) = (𝓡).id _ :=
  mirror_unique (Fits.refl (page X)) rfl

omit [Full F] in
lemma fits_array (I : Slots) {g : X ⟶ᵍ Y} {a : face X ⟶ᵍ face Y}
    (e : Fits (page X) (page Y) g a) :
    Fits (page ((𝓔).copy I ▣ X)) (page ((𝓔).copy I ▣ Y))
      ((𝓔).id _ ⊠ᵍ g) (arrayMap I a) := by
  rw [page_array, page_array]
  exact e.array I

lemma mirror_array (I : Slots) (X : 𝓔) (h : Hom X.lay X.lay) :
    mirror ((𝓔).id ((𝓔).copy I ▣ X)) h =
      arrayMap I (mirror ((𝓔).id X) h) := by
  have t := fits_array I (fits_mirror ((𝓔).id X) h)
  rw [Frame.par_id] at t
  exact mirror_unique t (mirror_lay ..)

omit [Full F] in
lemma fits_ctrl (I : Slots) (g : I → (X ⟶ᵍ Y)) (b : I → (X.phys ⟶ᵍ Y.phys))
    (h : Hom X.lay Y.lay) (e : ∀ i, Fits (page X) (page Y) (g i) (b i ⌣ₘ h)) :
    Fits (page ((𝓔).copy I ▣ X)) (page ((𝓔).copy I ▣ Y))
      ((𝓔).ctrl I g) (F.ctrl I b ⌣ₘ h) := by
  rw [page_array, page_array]
  exact Fits.ctrl (p := page X) (q := page Y) I g b h e

variable {W : Web (Mark.frame F τ)}

open Web

/-- Simultaneous invariance. -/
def Still (X : 𝓔) (x : W (face X)) : Prop :=
  ∀ h, mirror ((𝓔).id X) h ▷ᵍ x = x

lemma Still.regular {x : W (face X)} (hx : Still X x) : Regular (page X) x :=
  fun h _ _ _ _ => ⟨_, mirror_lay _ h, fits_mirror _ h, hx _⟩

lemma Travel.still [Lat W] [Loose W] {R : 𝓡} {p : Plot X R} {g : X ⟶ᵍ Y}
    {x : W R} {y : W (face Y)} (h : Travel p (page Y) g x y)
    (hx : Regular p x) : Still Y y :=
  fun k => (h.post ((fits_mirror _ k).travel y)).unique hx h

lemma still_all [Subsingleton X.lay.idx] (x : W (face X)) : Still X x := by
  intro h
  have eq : h = Hom.refl X.lay := Hom.ext _ _ fun _ => Subsingleton.elim _ _
  rw [eq, mirror_id, act_id]

lemma still_plain (D : τ → Slots) (x : W (face (plain D A))) :
    Still (plain D A) x :=
  have : Subsingleton (plain D A).lay.idx := inferInstanceAs (Subsingleton Empty)
  still_all x

lemma isClosed_still (X : 𝓔) :
    IsClosed {x : W (face X) | Still X x} := by
  unfold Still
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (W.continuous_act _) continuous_id

namespace Still

variable [Lat W] {x y : W (face X)}

lemma inf (hx : Still X x) (hy : Still X y) : Still X (x ⊓ y) := by
  intro h; rw [Lat.act_inf, hx, hy]

lemma sup (hx : Still X x) (hy : Still X y) : Still X (x ⊔ y) := by
  intro h; rw [Lat.act_sup, hx, hy]

lemma shift_closed (hx : Still X x) (t : ℝ) : Still X (shift x t) := by
  intro h; rw [Lat.act_shift, hx]

lemma chord_closed (hx : Still X x) (hy : Still X y) (t) : Still X (chord x y t) := by
  intro h; rw [act_chord, hx, hy]

variable [Loose W]

lemma stack (I : Slots) {x : I → W (face X)} (hx : ∀ i, Still X (x i)) :
    Still ((𝓔).copy I ▣ X) (lstk I x) := by
  intro h
  rw [mirror_array]
  exact (act_lstk I _ x).trans (congrArg (lstk I) (funext fun i => hx i h))

lemma mix (I : Slots) (g : I.GLQ) {x : W (face ((𝓔).copy I ▣ X))}
    (hx : Still ((𝓔).copy I ▣ X) x) :
    Still ((𝓔).copy I ▣ X) (lmix I (A := face X) g x) := by
  intro h
  have e := hx h
  rw [mirror_array] at e ⊢
  have c := congrArg (lmix I (A := face X) (W := W) g) e
  exact (Loose.lmix_act I g (mirror ((𝓔).id X) h) x).symm.trans c

end Still

lemma mirror_inv_fit (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) (x : W (face X)) :
    (fit Y)⁻¹ᵍ ▷ᵍ mirror g h ▷ᵍ x =
      coreGate D (mirrorRow g h) h ▷ᵍ (fit X)⁻¹ᵍ ▷ᵍ x := by
  rw [mirror, act_seq, act_seq, inv_act]

open C02
variable {σ : Type 1} {S : Signals F} {r : σ → Meter S τ}

lemma Grove.mirror_apex (p : Grove r D) (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) (a : σ) :
    mirror g h ▷ᵍ p.apex X a = p.apex Y a := by
  apply ((r a).W.act_isometry (fit Y)⁻¹ᵍ).injective
  rw [mirror_inv_fit, p.apex_inv, p.apex_inv, p.gate_hat, act_zero]

lemma Grove.still_apex (p : Grove r D) (X : 𝓔) (a : σ) :
    Still X (p.apex X a) :=
  fun h => p.mirror_apex _ h _

end OAI.NumberTheory.BSD.RADCOM.Enlarge
