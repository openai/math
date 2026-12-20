module
public import OAI.NumberTheory.HeckeWeil.G.Gaussian
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import OAI.NumberTheory.HeckeWeil.G.Beam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Scenes (stages marked with common registers)

To build coherent evolutions on a frame F, work only with
the spaces on registers in the image of F.
We still carry the full stage, in particular to apply future
replications.
-/

/-- A stage marked with a recoding of a frame F and with a
sequence of flips. We may only care about certain (e.g., initial)
indices. -/
structure Scene {P : Type} (ν : P → ℝ) (F : Frame) where
  st : Stage ν
  r : Recode F st.F
  f : Flips r

open OAI.NumberTheory.HeckeWeil.AR Web

namespace Scene

variable {P : Type} {ν : P → ℝ} {F : Frame}
variable {S T V : Scene ν F}

/-- A comparison on center points between webs of scenes. -/
structure Link (S T : Scene ν F) (W : Web S.st.F) (D : Web T.st.F) where
  pt : ∀ {A : F}, W (S.r A) → D (T.r A)
  zero (A) : pt (A := A) 0 = 0
  center {A} {x : W (S.r A)} : Center x → Center (pt x)
  metric {A} {x y : W (S.r A)} :
    Center x → Center y → dist (pt x) (pt y) = dist x y
  act {A B} {x : W (S.r A)} (g : A ⟶ᵍ B) :
    Center x → pt (S.r.map g ▷ᵍ x) = T.r.map g ▷ᵍ pt x
  ten {A B} {x : W (S.r A)} {y : W (S.r B)} :
    Center x → Center y →
    pt (S.r.zip A B ▷ᵍ (x ⊗ᵍ y)) = T.r.zip A B ▷ᵍ (pt x ⊗ᵍ pt y)

/-- Extension respecting the original frame. -/
structure Arrow (S T : Scene ν F) where
  gen : Link S T S.st.X T.st.X
  loc (v : P) : Link S T (S.st.Y v) (T.st.Y v)
  solar {A} {x : S.st.X (S.r A)} (v : P) (hx : Center x) :
    (loc v).pt (S.st.R v x) = T.st.R v (gen.pt x)
  height {A} {x : S.st.X (S.r A)} (hx : Center x) : T.st.h (gen.pt x) ≤ S.st.h x

variable {W : Web S.st.F} {D : Web T.st.F} {D' : Web V.st.F}

variable {A B : F}

namespace Link

def refl (S : Scene ν F) (W : Web S.st.F) : Link S S W W where
  pt x := x
  zero _ := rfl
  center h := h
  metric _ _ := rfl
  act _ _ := rfl
  ten _ _ := rfl

variable (a : Link S T W D) (b : Link T V D D')
variable {x y : W (S.r A)}

def trans : Link S V W D' where
  pt x := b.pt (a.pt x)
  zero _ := by rw [a.zero, b.zero]
  center hx := b.center (a.center hx)
  metric hx hy := (b.metric (a.center hx) (a.center hy)).trans (a.metric hx hy)
  act g hx := by rw [a.act g hx, b.act g (a.center hx)]
  ten hx hy := by rw [a.ten hx hy, b.ten (a.center hx) (a.center hy)]

/-- Respect a particular flip (and partial flip). -/
structure Sync (n : ℕ) : Prop where
  gate {A : F} {x : W (S.r A)} (hx : Center x) :
    a.pt (S.f.gate n A ▷ᵍ x) = T.f.gate n A ▷ᵍ a.pt x
  part {A B : F} {x : W (S.r (A ▣ B))} (hx : Center x) :
    a.pt (S.f.part n A B ▷ᵍ x) = T.f.part n A B ▷ᵍ a.pt x

lemma sync_refl (n : ℕ) : (refl S W).Sync n := ⟨fun _ => rfl, fun _ => rfl⟩

lemma Sync.trans {a : Link S T W D} {b : Link T V D D'} {n : ℕ}
    (ha : a.Sync n) (hb : b.Sync n) : (a.trans b).Sync n where
  gate hx := (congrArg b.pt (ha.gate hx)).trans (hb.gate (a.center hx))
  part hx := (congrArg b.pt (ha.part hx)).trans (hb.part (a.center hx))

lemma size_eq (hx : Center x) : size (a.pt x) = size x := by
  simpa [a.zero, dist_origin] using a.metric hx center_zero

lemma pair_eq (hx : Center x) (hy : Center y) :
    pair (a.pt x) (a.pt y) = pair x y := by
  unfold pair; rw [a.size_eq hx, a.size_eq hy, a.metric hx hy]

lemma chord_pt [CompleteCat W] [CompleteCat D] (hx : Center x) (hy : Center y) (t) :
    a.pt (chord x y t) = chord (a.pt x) (a.pt y) t := by
  apply eq_chord
  · rw [a.metric (hx.chord hy t) hx, a.metric hx hy, dist_chord_left]
  · rw [a.metric (hx.chord hy t) hy, a.metric hx hy, dist_chord_right]

lemma dil_pt [Lat W] [Lat D] [Conic W] [Conic D] (hx : Center x) (t) :
    a.pt (dil t x) = dil t (a.pt x) := by
  rcases le_total t 0 with ht | ht
  · simp [dil_nonpos ht, a.zero]
  have h : pair (a.pt (dil t x)) (dil t (a.pt x)) = (t * size x) ^ 2 := by
    rw [pair_dil_right ht, a.pair_eq (hx.dil t) hx, pair_dil_left ht, pair_self]
    ring
  apply eq_of_pair
  · rw [h, a.size_eq (hx.dil t), size_dil ht]
  · rw [h, size_dil ht, a.size_eq hx]

end Link

namespace Arrow

def refl (S : Scene ν F) : Arrow S S where
  gen := .refl ..
  loc _ := .refl ..
  solar _ _ := rfl
  height _ := le_rfl

def trans (a : Arrow S T) (b : Arrow T V) : Arrow S V where
  gen := a.gen.trans b.gen
  loc v := (a.loc v).trans (b.loc v)
  solar v hx := (congrArg (b.loc v).pt (a.solar v hx)).trans (b.solar v (a.gen.center hx))
  height hx := (b.height (a.gen.center hx)).trans (a.height hx)

structure Sync (a : Arrow S T) (n : ℕ) : Prop where
  gen : a.gen.Sync n
  loc (v : P) : (a.loc v).Sync n

variable {a : Arrow S T} {b : Arrow T V} {m n : ℕ}

lemma sync_refl : (refl S).Sync n := ⟨Link.sync_refl _, fun _ => Link.sync_refl _⟩

lemma Sync.trans (ha : a.Sync n) (hb : b.Sync n) : (a.trans b).Sync n :=
  ⟨ha.gen.trans hb.gen, fun v => (ha.loc v).trans (hb.loc v)⟩

/-- Respect the first n flips (including partial action). -/
def Pres (a : Arrow S T) (n : ℕ) : Prop := ∀ ⦃m⦄, m < n → a.Sync m

lemma pres_refl : (refl S).Pres n := fun _ _ => sync_refl

lemma Pres.trans (ha : a.Pres n) (hb : b.Pres n) : (a.trans b).Pres n :=
  fun _ h => (ha h).trans (hb h)

lemma Pres.weaken (ha : a.Pres n) (h : m ≤ n) : a.Pres m :=
  fun _ k => ha (k.trans_le h)

end Arrow

/-- Starting scene for upgrading a stage; trivial flips. -/
@[implicit_reducible] def start (s : Stage ν) : Scene ν s.F where
  st := s
  r := Recode.refl _
  f := {
    gate := fun _ _ => s.F.id _
    sq := fun _ _ => by simp
    natural := fun _ _ => by simp
    zip := fun _ _ _ => by simp
  }

def Link.emb {s : Stage ν} {T : Scene ν s.F} {W : Web s.F} {D : Web T.st.F}
    (a : Link (start s) T W D) : CEmb W D T.r where
  pt x := a.pt x
  zero _ := a.zero _
  center hx := a.center hx
  dist hx hy := a.metric hx hy
  act g _ hx := a.act g hx
  ten hx hy := by
    have h := a.ten hx hy
    rw [show (start s).r.zip _ _ = (start s).st.F.id _ from rfl, act_id] at h
    exact h

def Arrow.step {s : Stage ν} {T : Scene ν s.F} (a : Arrow (start s) T) :
    Step s T.st where
  r := T.r
  gen := a.gen.emb
  loc v := (a.loc v).emb
  solar v _ hx := a.solar v hx
  height hx := a.height hx

end OAI.NumberTheory.HeckeWeil.G.Scene
