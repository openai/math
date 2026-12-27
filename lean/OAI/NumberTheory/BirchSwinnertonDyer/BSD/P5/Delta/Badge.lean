module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Sprig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Static

/-!
# Intertwining relative-clock marks through stationary steps

A badge here means Wallet root marks at each pinned venue, with
the compatibility and detection properties supplied separately by
the test. Here we deduce compatibility through pond removals.

The spare need not occur on the auxiliary stars (in fact avoids
them all). Thus even though removal is compatible with the
sectors on common axes, this does not directly test phase relative
to the spare. **Augment both source and target with sprig**:
now use sector compatibility, and cancel back by the rank
squeeze through these restrictions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P4
variable {s : Setting} {S T V : Venue s.k}

namespace Venue

abbrev pier (S T : Venue s.k) := S.quay ⟶ T.quay

abbrev chime (S : Venue s.k) (σ : Set (ℝ → ℝ)) : S.drum ⟶ S.drum := (Wallet.add s.W).map (s.bell.cut S σ)

namespace Sounds

variable {a a' : pier S T} {f f' : S.drum ⟶ T.drum}

lemma unique (h : Sounds a f) (h' : Sounds a' f') (e : a = a') : f = f' := by
  subst a'
  exact (Wallet.bill s.W).map_injective (h.eq.symm.trans h'.eq)

open Wide in
private lemma bridge {C : Type*} [Category* C] [Preadditive C]
    {X Y Z : Band C} {u : X ⟶ Y} {v : Y ⟶ Z} {w : X ⟶ Z} (e : w = u ≫ v)
    {l i j k} {A : u.Allows l l} {A' : u.Allows i j}
    {B : v.Allows l l} {B' : v.Allows j k}
    {F G} (h : u.app A A' = F) (g : v.app B B' = G)
    {H : w.Allows l l} {H' : w.Allows i k} :
    w.app H H' = F ≫ G := by
  subst F G w
  exact (Band.Hom.app_app ..).symm

lemma comp (h : Sounds a f) {b : pier T V} {g} (k : Sounds b g) :
    Sounds (a ≫ b) (f ≫ g) := by
  refine ⟨h.lower.comp k.lower, h.upper.comp k.upper, ?_⟩
  exact bridge (Shore.comp_band s.p a b) h.eq k.eq

lemma exists_of (a : pier S T) (r : S.rim = T.rim)
    (h : ∀ i, Shore.Hom.Allows a s.p i i) :
    ∃ f, Sounds a f := by
  have t : Shore.Hom.Allows a s.p S.rim T.rim := r ▸ h _
  exact ⟨⟨_⟩, h _, t, rfl⟩

lemma epi (h : Sounds a f) (r : S.rim = T.rim) (c : Shore.Hom.Crest a) :
    Epi f := by
  have aux (i j : ℝ) (e : i=j) (u : Shore.Hom.Allows a s.p i j) :
      Epi ((Shore.Hom.band a s.p).app h.lower u) := by
    subst j
    have := c.band s.p (0 : ℤ) i
    infer_instance
  apply (Wallet.bill s.W).epi_of_epi_map
  rw [← h.eq]
  exact aux _ _ (congrArg _ r) h.upper

end Sounds

/-! Read the pond steps. -/

abbrev walk (h : S.coast ≤ T.coast) : pier S T :=
  ((s.C.pond s.Y).arr h :)

abbrev notch (S : Venue s.k) (σ : Set (ℝ → ℝ)) : pier S S :=
  ((s.C.pond s.Y).cut S.coast σ :)

abbrev rev {σ} (h : S.coast.Clip T.coast σ) : pier T S :=
  ((s.C.pond s.Y).inv h :)

abbrev strip (m : Paddle s.R.b) {j r} (h : S.coast.Cover T.coast j r m.w) : pier T S :=
  ((s.C.pond s.Y).remove m h :)

lemma sound_walk (h : S.coast ≤ T.coast) (u : S.Strike T) :
    Sounds (walk h) u.beat :=
  sound_strike u

lemma sound_notch (hs : S.Calm) (σ) : Sounds (S.notch σ) (S.chime σ) :=
  sound_bell hs σ

lemma rev_sounds {σ} (h : S.coast.Clip T.coast σ) (r : S.rim = T.rim)
    (hs : S.Short) : ∃ f, Sounds (rev h) f :=
  Sounds.exists_of _ r.symm (S.valid.allows_unclip T.valid s.Y (s.C.rock_clip h) hs.at_p)

lemma strip_sounds (m : Paddle s.R.b) (hm : m.place ≠ s.v)
    {j r} (h : S.coast.Cover T.coast j r m.w) (e : S.rim = T.rim) :
    ∃ f, Sounds (strip m h) f :=
  Sounds.exists_of _ e.symm (fun _ => (s.C.fits_cRemove m s.Y h).carry_allows (by
    rw [show s.C.fare m S.coast T.coast j r s.v = 0 from Finsupp.single_eq_of_ne hm.symm,
        sub_zero]))

lemma rev_strike {σ} (h : S.coast.Clip T.coast σ) (e : S.rim = T.rim)
    (hs : S.Short) (ht : T.Short) :
    S.Strike T := by
  have root : S.base.star.root = T.base.star.root := h.center
  have face : S.face = T.face := h.face
  refine ⟨⟨hs,ht,by rw [face],h.le⟩,?_⟩
  rw [fee,P3.Stars.Aster.primaryFee_same s.Y root,e]
  exact le_rfl

end Venue
open Venue

abbrev Badge (s : Setting) := ∀ S : Venue s.k, s.k.Bin → (S.drum ⟶ S.drum)

namespace Badge
variable (p : Badge s)

/-- Intertwining each root mark. -/
def Keeps (f : S.drum ⟶ T.drum) : Prop :=
  ∀ x, p S x ≫ f = f ≫ p T x

/-- Read with intertwining. -/
def Stationary (a : pier S T) : Prop :=
  ∃ f, Sounds a f ∧ p.Keeps f

structure Strong : Prop where
  cut {S : Venue s.k} : S.Short → ∀ {σ}, IsSector S.face σ → p.Keeps (S.chime σ)
  beat {S T : Venue s.k} (u : S.Strike T) : S.root = T.root → p.Keeps u.beat
  plus {S : Venue s.k} (sp : Sprig s) : S.Outside → sp.n = S.rim → p.Keeps (S.leap sp)
  paper_cut {S : Venue s.k} (sp : Sprig s) : S.Outside → S.Short → ∀ x,
    p (S.plus sp) x = (S.plus sp).chime (paper sp S.root x)

/-- Detection property of all sprig augmentations, by a rank squeeze. -/
def Sharp (s : Setting) : Prop :=
  ∀ {S : Venue s.k}, S.Outside → ∀ {X : s.A} (f g : X ⟶ S.drum),
    (∀ sp : Sprig s, sp.n = S.rim → f ≫ S.leap sp = g ≫ S.leap sp) → f = g

variable {p} (d : p.Strong)
include d

lemma Strong.notch (hs : S.Short) {σ} (hσ : IsSector S.face σ) :
    p.Stationary (S.notch σ) :=
  ⟨_,sound_notch hs.at_p σ,d.cut hs hσ⟩

lemma Strong.rev {σ} (h : S.coast.Clip T.coast σ) (e : S.rim = T.rim)
    (hs : S.Short) (ht : T.Short) :
    p.Stationary (rev h) := by
  obtain ⟨f,k⟩ := rev_sounds h e hs
  refine ⟨_,k,fun x => ?_⟩
  have u := rev_strike h e hs ht
  have j := sound_walk h.le u
  have eq := (j.comp k).unique (sound_notch hs.at_p σ) ((s.C.pond_laws s.Y).arr_inv h)
  have := j.epi e (s.C.pond_crest s.Y h.toShrink)
  rw [← cancel_epi u.beat, ← Category.assoc, ← d.beat u h.center x,
    Category.assoc,eq,d.cut hs h.sector x, ← Category.assoc, eq]

lemma Strong.strip (sharp : Sharp s) (m : Paddle s.R.b) (hm : m.place ≠ s.v)
    {j r} (h : S.coast.Cover T.coast j r m.w) (e : S.rim = T.rim)
    (xs : S.Outside) (xt : T.Outside)
    (hs : S.Short) (ht : T.Short) :
    p.Stationary (strip m h) := by
  obtain ⟨f,k⟩ := strip_sounds m hm h e
  refine ⟨_,k,fun x => sharp xs _ _ ?_⟩
  intro sp i
  have h' := S.plus_cover T sp h xs xt
  obtain ⟨g,k'⟩ := strip_sounds m hm h' e
  have sq : f ≫ S.leap sp = T.leap sp ≫ g :=
    (k.comp (S.sound_leap sp xs)).unique ((T.sound_leap sp xt).comp k')
      (((s.C.pond_laws s.Y).remove_arr m h h'
        (S.plus_graft sp xs).le (T.plus_graft sp xt).le) :)
  have tw : p (T.plus sp) x ≫ g = g ≫ p (S.plus sp) x := by
    have root : T.root = S.root := h.center
    rw [d.paper_cut sp xs hs x, d.paper_cut sp xt ht x, root]
    symm
    have cs : (S.plus sp).Calm := S.plus_short sp hs.at_p
    have ct : (T.plus sp).Calm := T.plus_short sp ht.at_p
    exact (k'.comp (sound_notch cs _)).unique ((sound_notch ct _).comp k')
      (((s.C.pond_laws s.Y).remove_cut m h' (plus_sector sp S x)) :)
  rw [Category.assoc, sq, ← Category.assoc, d.plus sp xt (by rw [i,e]) x, Category.assoc,
    tw, ← Category.assoc, ← sq, Category.assoc, Category.assoc, d.plus sp xs i x]

end Badge


open Weft Rope

lemma readsSteps (s : Setting) : ReadsSteps s := by
  intro a b h m n u
  have t := sound_walk ((s.track.place_le a b m n).mpr h) u
  exact ⟨t.lower,t.upper,t.eq⟩

lemma place_outside (s : Setting) (a : Test P₀) (n) :
    (s.track.place a n).Outside := by
  intro h
  obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
  exact s.spare_ne i e.symm

lemma Badge.Strong.pond {p : Badge s} (d : p.Strong) (sharp : Sharp s)
    {a b} (e : Step P₀ a b) (h : quiet e) (n : ℕ) :
    Stationary (S := s.track.place a n) (T := s.track.place b n)
      p ((runs_s s).step e :) := by
  let R := s.B.toStars (short P₀)
  have hm : s.B.rudder.place ≠ s.v := s.B.rudder_allowed (S := ∅) s.p
  have hw : s.B.rudder.w = P₀.F := rfl
  have hs := s.place_short a n
  have ht := s.place_short b n
  have xs := place_outside s a n
  have xt := place_outside s b n
  cases e with
  | arr => exact h.elim
  | cut _ e => exact (d.notch hs (e.rename R.e) :)
  | inv _ e => exact (d.rev (e.rename R) (by rfl) ht hs :)
  | direct _ e => exact (d.strip sharp s.B.rudder hm ((e.cover hw).rename R) (by rfl) xt xs ht hs :)
  | branch _ _ _ e => exact (d.strip sharp s.B.rudder hm ((e.cover hw).rename R) (by rfl) xt xs ht hs :)

variable {r : ShelfRig s}

abbrev banner (P : Page r.ledger) : Badge s :=
  fun S => (rootMark P S).cut

lemma gives_twine {a : pier S T} {P : Page r.ledger} {f}
    (h : Sounds a f) (k : (banner P).Keeps f) :
    Twine ((rootMark P S).map (Wallet.bill s.W)) ((rootMark P T).map (Wallet.bill s.W))
      ((Shore.Hom.band a s.p).app h.lower h.upper) := by
  rw [h.eq]
  exact Twine.map (Wallet.bill s.W) k

def staticOfPage (sharp : Badge.Sharp s)
    (P : Page r.ledger)
    (d : (banner P).Strong)
    (t : Threaded P)
    (c : ∃ op, Compass s _ (P.rot (Desk.reference s.k) 1) op)
    (i : ∀ S x, ∃ f, (Wallet.add s.W).map f = banner P S x) :
    Static s := by
  refine ⟨r,P,c,t,fun _ _ _ => i _ _, ?_⟩
  intro a b e h n
  obtain ⟨f,h,k⟩ := d.pond sharp e h n
  exact ⟨h.lower,h.upper,(gives_twine h k :)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
