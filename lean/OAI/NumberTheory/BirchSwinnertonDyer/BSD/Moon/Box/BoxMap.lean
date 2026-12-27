module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Boxdot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Raw

/-!
# Raw maps on box cotensors

Action of `boxdot` on raw maps; flip and associator.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {p : Nat.Primes}
variable {A A' A'' B B' B'' C C' : Box X} {i j : ℤ}

/-- Testing a raw map for section preservation. -/
theorem glMap_dot (u : ∀ x, homAt (boxdot p A B) C x)
    (sym : ∀ ⦃Z⦄ (g : Z ⟶ X) (n : ℕ) (i j : ℤ)
      (a : (pull g A).sec) (b : (pull g B).sec),
      Killed p n a → Killed p n b →
      (pull g A).sec.Deg i a → (pull g B).sec.Deg j b →
      C.Gl g (fun z => u (g z) (Cot.sym p n (a z) (b z)))) :
    GlMap _ _ u :=
  fun _ _ _ hs => gl_map_dot_deg _ (fun x => map_add (u x)) sym hs

theorem kill_at {n : ℕ} {a : A.sec} (ha : Killed p n a) (x : X.Pt) :
    Killed p n (a x) :=
  ha.map (A.eval x)

namespace boxdot

open DG iHom

variable (p A B) in
/-- Raw symmetry. -/
def flip : (boxdot p A B).raw (boxdot p B A) :=
  ⟨fun _ => ofHom (dgCot.flip p _ _), glMap_dot _ (by
      intro Z g n i j a b ha hb da db
      exact ((gl_boxdot_sym hb ha).tw (i*j)).congr fun z =>
        (dgCot.flip_sym (sec.deg_iff.mp da z) (sec.deg_iff.mp db z)).symm),
    joint_of_deg 0 (fun _ => deg_ofHom _)⟩

theorem closed_flip : (flip p A B).Closed 0 :=
  ⟨raw.deg_iff.mpr (fun _ => deg_ofHom _), raw.cycle_iff.mpr (fun _ => cycle_ofHom _)⟩

theorem flip_apply (x : X.Pt) : flip p A B x = ofHom (dgCot.flip p _ _) := by rfl

theorem rp_flip (f : Y ⟶ X) : rp f (flip p A B) = flip p (pull f A) (pull f B) := by rfl

@[simp] theorem flip_flip : (flip p B A).comp (flip p A B) = rid _ :=
  raw.ext' fun _ _ => dgCot.flip_flip _

theorem bij_flip : (flip p A B).Bij := by
  intro x
  have l : Function.LeftInverse (flip p B A x) (flip p A B x) := fun _ => dgCot.flip_flip _
  exact ⟨l.injective, fun c => ⟨flip p B A x c, dgCot.flip_flip _⟩⟩

private def germwise (m : ∀ x, (homAt A B x).Hom (homAt A' B' x))
    (h : ∀ u : A.raw B, GlMap A' B' (fun x => m x (u x))) :
    (A.raw B).Hom (A'.raw B') where
  toFun u := ⟨_, h u, u.joint.map m⟩
  map_zero' := raw.ext fun x => map_zero (m x)
  map_add' u v := raw.ext fun x => map_add (m x) (u x) (v x)
  map_deg := ofDeg_zero.mpr fun _ _ d => raw.deg_iff.mpr fun x =>
    (m x).deg₀ (raw.deg_iff.mp d x)
  d_map u := raw.ext fun x => (m x).d_map (u x)

variable (p B) in
/-- Left slot varies. -/
def whiskerRight :
    (A.raw A').Hom ((boxdot p A B).raw (boxdot p A' B)) := by
  refine germwise (fun _ => dgCot.whiskerRight p _) (fun u => glMap_dot _ ?_)
  intro Z g n _ _ a b ha hb _ _
  exact ((u.gl a.glPull).dot_sym b.glPull
    (fun z => (kill_at ha z).map (u (g z))) (kill_at hb)).congr fun z =>
    (dgCot.whiskerRight_sym _ (kill_at ha z) (kill_at hb z)).symm

variable (p A) in
/-- Right slot varies; Koszul sign. -/
def whiskerLeft :
    (B.raw B').Hom ((boxdot p A B).raw (boxdot p A B')) := by
  refine germwise (fun _ => dgCot.whiskerLeft p _) (fun v _ _ _ hs => ?_)
  exact ((flip p B' A).gl ((whiskerRight p A v).gl ((flip p A B).gl hs))).congr fun z =>
    (dgCot.whiskerLeft_flip_flip ..).symm

variable (u : A.raw A') (v : B.raw B')

theorem whiskerRight_apply (x : X.Pt) :
    whiskerRight p B u x = dgCot.whiskerRight p _ (u x) := by rfl
theorem whiskerLeft_apply (x : X.Pt) :
    whiskerLeft p A v x = dgCot.whiskerLeft p _ (v x) := by rfl

theorem rp_whiskerRight (f : Y ⟶ X) :
    rp f (whiskerRight p B u) = whiskerRight p (pull f B) (rp f u) := by rfl
theorem rp_whiskerLeft (f : Y ⟶ X) :
    rp f (whiskerLeft p A v) = whiskerLeft p (pull f A) (rp f v) := by rfl

@[simp] theorem whiskerRight_rid : whiskerRight p B (rid A) = rid _ :=
  raw.ext fun _ => dgCot.whiskerRight_id
@[simp] theorem whiskerLeft_rid : whiskerLeft p A (rid B) = rid _ :=
  raw.ext fun _ => dgCot.whiskerLeft_id

theorem whiskerRight_comp (w : A'.raw A'') :
    whiskerRight p B (w.comp u) = (whiskerRight p B w).comp (whiskerRight p B u) :=
  raw.ext fun x => dgCot.whiskerRight_comp (w x) (u x)
theorem whiskerLeft_comp (w : B'.raw B'') :
    whiskerLeft p A (w.comp v) = (whiskerLeft p A w).comp (whiskerLeft p A v) :=
  raw.ext fun x => dgCot.whiskerLeft_comp (w x) (v x)

theorem flip_whiskerRight :
    (flip p A' B).comp (whiskerRight p B u) = (whiskerLeft p B u).comp (flip p A B) :=
  raw.ext' fun x z => dgCot.flip_whiskerRight (u x) z
theorem flip_whiskerLeft :
    (flip p A B').comp (whiskerLeft p A v) = (whiskerRight p A v).comp (flip p A B) :=
  raw.ext' fun x z => dgCot.flip_whiskerLeft (v x) z

variable {u v}

theorem exchange (du : (A.raw A').Deg i u) (dv : (B.raw B').Deg j v) :
    (whiskerLeft p A' v).comp (whiskerRight p B u) =
      tw (i*j) ((whiskerRight p B' u).comp (whiskerLeft p A v)) := by
  refine raw.ext' fun x z => ?_
  rw [raw.tw_apply,iHom.tw_apply]
  exact dgCot.exchange (raw.deg_iff.mp du x) (raw.deg_iff.mp dv x) z

theorem exchange_u (du : (A.raw A').Deg 0 u) (v : B.raw B') :
    (whiskerLeft p A' v).comp (whiskerRight p B u) =
      (whiskerRight p B' u).comp (whiskerLeft p A v) := by
  induction v using DG.induction with
  | deg _ _ dv => rw [exchange du dv]; simp
  | add _ _ h k => simp [h,k]

theorem exchange_v (u : A.raw A') (dv : (B.raw B').Deg 0 v) :
    (whiskerLeft p A' v).comp (whiskerRight p B u) =
      (whiskerRight p B' u).comp (whiskerLeft p A v) := by
  induction u using DG.induction with
  | deg _ _ du => rw [exchange du dv]; simp
  | add _ _ h k => simp [h,k]

theorem closed_whiskerRight (hu : u.Closed i) : (whiskerRight p B u).Closed i :=
  ⟨(whiskerRight p B).deg₀ hu.deg, (whiskerRight p B).cycle hu.cyc⟩
theorem closed_whiskerLeft (hv : v.Closed i) : (whiskerLeft p A v).Closed i :=
  ⟨(whiskerLeft p A).deg₀ hv.deg, (whiskerLeft p A).cycle hv.cyc⟩

variable (p) in
/-- Vary both slots (right first). -/
@[expose] def map (u : A.raw A') (v : B.raw B') :
    (boxdot p A B).raw (boxdot p A' B') :=
  (whiskerRight p B' u).comp (whiskerLeft p A v)

theorem closed_map (hu : u.Closed i) (hv : v.Closed j) : (map p u v).Closed (i+j) :=
  (closed_whiskerRight hu).comp (closed_whiskerLeft hv)

theorem map_germ (hu : u.Closed 0) (hv : v.Closed 0) (x : X.Pt) (z) :
    map p u v x z = dgCot.map p (hu.hom x) (hv.hom x) z :=
  by
    rw [dgCot.map_whisker,map,raw.comp_apply,iHom.comp_apply,
      whiskerRight_apply,whiskerLeft_apply]
    simp [RawMap.Closed.hom]
    rfl

theorem rp_map (f : Y ⟶ X) (u : A.raw A') (v : B.raw B') :
    rp f (map p u v) = map p (rp f u) (rp f v) := by rfl

section Assoc

variable (p A B C) in
private theorem gl_assoc :
    GlMap (boxdot p (boxdot p A B) C) (boxdot p A (boxdot p B C))
      (fun _ => ofHom (dgCot.assoc p _ _ _)) := by
  intro Y f s hs
  refine gl_map_of_realizes (B := boxdot p A (boxdot p B C))
    (fun x z => dgCot.assoc p (A.stalk x) (B.stalk x) (C.stalk x) z)
    (fun _ _ _ => map_add ..)
    (fun _ z => ∃ n a b c, Killed p n a ∧ Killed p n b ∧ Killed p n c ∧
      z = Cot.sym p n (Cot.sym p n a b) c) ?_ ?_ f s hs
  · intro x P pure add z
    exact Cot.induction3 (motive := P) z
      (fun _ _ _ _ ha hb hc => pure _ ⟨_,_,_,_,ha,hb,hc,rfl⟩) add
  · rintro Y f P k y _ ⟨n,a,b,c,ha,hb,hc,rfl⟩
    refine (pull f A).realizeKilled p n
      (fun y a => ∀ (b : B.stalk (f y)) (c : C.stalk (f y)), Killed p n b → Killed p n c →
        P y (Cot.sym p n (Cot.sym p n a b) c))
      ?_ y a ha b c hb hc
    intro Z g hg a ha
    refine realizeKilled₂ (pull (g ≫ f) B) (pull (g ≫ f) C) p n
      (fun z b c => P (g z) (Cot.sym p n (Cot.sym p n (a z) b) c)) ?_
    intro W i hi b c hb hc
    let aa : (pull ((i ≫ g) ≫ f) A).sec := (pull (g ≫ f) A).res i a
    have ka : Killed p n aa := ha.map ((pull (g ≫ f) A).res i)
    refine k (i ≫ g) (hi.comp hg) _ ⟨(gl_boxdot_sym ka hb).dot_sym c.glPull
      (fun _ => Cot.killed_sym) (kill_at hc), ?_⟩
    exact (aa.glPull.dot_sym (gl_boxdot_sym hb hc) (kill_at ka)
      (fun _ => Cot.killed_sym)).congr fun _ => (dgCot.assoc_sym ..).symm

variable (p A B C) in
/-- Raw associator. -/
def assoc : (boxdot p (boxdot p A B) C).raw (boxdot p A (boxdot p B C)) :=
  ⟨_,gl_assoc p A B C,joint_of_deg 0 (fun _ => deg_ofHom _)⟩

theorem closed_assoc : (assoc p A B C).Closed 0 :=
  ⟨raw.deg_iff.mpr (fun _ => deg_ofHom _), raw.cycle_iff.mpr (fun _ => cycle_ofHom _)⟩

theorem assoc_apply (x : X.Pt) :
    assoc p A B C x = ofHom (dgCot.assoc p _ _ _) := by rfl

theorem rp_assoc (f : Y ⟶ X) :
    rp f (assoc p A B C) = assoc p (pull f A) (pull f B) (pull f C) := by rfl

theorem bij_assoc : (assoc p A B C).Bij := fun _ => dgCot.assoc_bijective

theorem assoc_natural_left (u : A.raw A') :
    (assoc p A' B C).comp (whiskerRight p C (whiskerRight p B u)) =
      (whiskerRight p (boxdot p B C) u).comp (assoc p A B C) :=
  raw.ext' fun x z => dgCot.assoc_natural_left (u x) z

theorem assoc_natural_middle (v : B.raw B') :
    (assoc p A B' C).comp (whiskerRight p C (whiskerLeft p A v)) =
      (whiskerLeft p A (whiskerRight p C v)).comp (assoc p A B C) :=
  raw.ext' fun x z => dgCot.assoc_natural_middle (v x) z

theorem assoc_natural_right (w : C.raw C') :
    (assoc p A B C').comp (whiskerLeft p (boxdot p A B) w) =
      (whiskerLeft p A (whiskerLeft p B w)).comp (assoc p A B C) :=
  raw.ext' fun x z => dgCot.assoc_natural_right (w x) z

end Assoc
end boxdot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
