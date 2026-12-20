module

public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Restrict
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing
import OAI.NumberTheory.Transcendence.Geo.Topos.GodFlip
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAction

/-! # Cup products on cohomology of modules -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

variable {S T : Site} {R : RingSh S} {V : RingSh T}
variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {X : ModSh R} {Y : ModSh R} {Z : ModSh R}
  {i j k : ℤ}

namespace Pairing

variable (p : M.Pairing N P)

def ab : M.ab.Pairing N.ab P.ab where
  app s := Cx.biAdd (fun (x : M s) (y : N s) => p s x y) (by simp) (by simp)
  map := p.good

abbrev single := p.ab.singleZero

abbrev rg := p.single.rg

def cup (e : i+j=k) : M.H i →+ N.H j →+ P.H k := p.rg.H e

lemma cup_assoc (q : P.Pairing X Z) (r : N.Pairing X Y) (s : M.Pairing Y Z)
    (a : ∀ t x y z, q t (p t x y) z = s t x (r t y z))
    {ij jk n : ℤ} (h : i+j=ij) (g : j+k=jk) (e : ij+k=n)
    (x : M.H i) (y : N.H j) (z : X.H k) :
    q.cup e (p.cup h x y) z = s.cup (by omega) x (r.cup g y z) :=
  let m : p.ab.Assoc q.ab r.ab s.ab := a
  have h0 : (0:ℤ) + 0 = 0 := rfl
  (m.single h0 h0 h0).rg.H h g e x y z

lemma flip_cup (e : i+j=k) (y : N.H i) (x : M.H j) :
    p.flip.cup e y x = Cx.sign (i*j) • p.cup (by omega) x y := by
  change p.ab.flip.singleZero.rg.H e y x = _
  rw [← AbSh.Pairing.flip_singleZero, CxSh.Pairing.flip_rg_H, Cx.Pairing.flip_H_apply]
  rfl

section
variable {A : Type*} [CommRing A] (α : A →+* R.Sections)

lemma bilinear_single :
    letI := M.scalar α
    letI := N.scalar α
    letI := P.scalar α
    p.single.Bilinear A := by
  let := M.scalar α
  let := N.scalar α
  let := P.scalar α
  suffices p.ab.Bilinear A from this.single rfl
  exact ⟨fun t a x y => (p t).map_smul₂ (α a t ()) x y,
    fun t a x y => (p t x).map_smul (α a t ()) y⟩

lemma cup_smul_left (e : i+j=k) (a : A) (x : M.H i) (y : N.H j) :
    letI := M.scalar α
    letI := P.scalar α
    p.cup e (a • x) y = a • p.cup e x y := by
  let := M.scalar α
  let := N.scalar α
  let := P.scalar α
  exact (p.bilinear_single α).rg.left.H e a x y

lemma cup_smul_right (e : i+j=k) (a : A) (x : M.H i) (y : N.H j) :
    letI := N.scalar α
    letI := P.scalar α
    p.cup e x (a • y) = a • p.cup e x y := by
  let := M.scalar α
  let := N.scalar α
  let := P.scalar α
  exact (p.bilinear_single α).rg.right.H e a x y

end

section
variable {M' : ModSh V} {N' : ModSh V} {P' : ModSh V} (p' : M'.Pairing N' P')
variable {f : Geom T S} {φ : RingSh.Map f R V}
  (a : Map φ M M') (b : Map φ N N') (c : Map φ P P')

lemma mapsArrow_single
    (h : ∀ t x y, c t (p _ x y) = p' t (a t x) (b t y)) :
    p.single.MapsArrow p'.single
      (a.arrow.single 0) (b.arrow.single 0) (c.arrow.single 0) :=
  let m : p.ab.MapsArrow p'.ab a.arrow b.arrow c.arrow := ⟨rfl,rfl,h⟩
  m.single rfl

lemma arrow_cup
    (h : ∀ t x y, c t (p _ x y) = p' t (a t x) (b t y))
    (e : i+j=k) (x : M.H i) (y : N.H j) :
    c.H k (p.cup e x y) = p'.cup e (a.H i x) (b.H j y) :=
  (p.mapsArrow_single p' a b c h).rg.H e x y
end

section
variable (q : X.Pairing Y Z) (a : M.Hom X) (b : N.Hom Y) (c : P.Hom Z)

lemma maps_single
    (h : ∀ t x y, c t (p t x y) = q t (a t x) (b t y)) :
    p.single.Maps q.single (a.ab.single 0) (b.ab.single 0) (c.ab.single 0) :=
  let m : p.ab.Maps q.ab a.ab b.ab c.ab := h
  m.single rfl

lemma map_cup
    (h : ∀ t x y, c t (p t x y) = q t (a t x) (b t y))
    (e : i+j=k) (x : M.H i) (y : N.H j) :
    c.H k (p.cup e x y) = q.cup e (a.H i x) (b.H j y) :=
  (p.maps_single q a b c h).rg.H e x y

end

lemma cup_hZero_left (x : M.Sections) (a : N.Hom P)
    (h : ∀ t y, p t (x t ()) y = a t y)
    (y : N.H i) :
    p.cup (zero_add i) (M.hZero x) y = a.H i y := by
  let U := Sh.const S Unit
  let s := (AbSh.single.mk 0 M.ab).onSection U x
  have hs : p.single.ActsLeft s (a.ab.single 0) := by
    intro t u j z
    exact Cx.single.ext (h t (Cx.single.val z))
  obtain ⟨y,hy,rfl⟩ := Cx.cl_surj y
  let x' : M.ab.SectionsOn U := x
  change ((p.single.onCochains U).H _) (M.ab.sectionEquivOn U 0 x') _ =
    ((a.ab.single 0).onCochains U).H i _
  rw [AbSh.sectionEquivOn_apply, Cx.Pairing.H_cl _ _ _ hy, Cx.Hom.H_cl _ hy, hs.onCochains]
  exact (M.ab.cycle_single_section ..).map _

lemma cup_hZero_right (y : N.Sections) (a : M.Hom P)
    (h : ∀ t x, p t x (y t ()) = a t x)
    (x : M.H i) :
    p.cup (add_zero i) x (N.hZero y) = a.H i x := by
  rw [← p.flip.cup_hZero_left y a h, flip_cup]
  simp

private lemma maps_rg_left (q : X.Pairing N Z) (a : M.Hom X) (b : P.Hom Z)
    (h : ∀ t x y, b t (p t x y) = q t (a t x) y) :
    p.rg.Maps q.rg (a.ab.single 0).rg (.id _) (b.ab.single 0).rg := by
  simpa [show (Hom.id N).ab = .id N.ab from rfl] using (p.maps_single q a (.id _) b h).rg

end Pairing

lemma ShortExact.conn_pair_cup {f : M.Hom N} {g : N.Hom P}
    {a : X.Hom Y} {b : Y.Hom Z} {W : ModSh R}
    (s : ShortExact f g) (t : ShortExact a b)
    (p : M.Pairing W X) (q : N.Pairing W Y) (r : P.Pairing W Z)
    (h : ∀ u x y, a u (p u x y) = q u (f u x) y)
    (l : ∀ u x y, b u (q u x y) = r u (g u x) y)
    {i' k' : ℤ} (e : i+j=k) (hi : i+1=i') (hk : k+1=k')
    (x : P.H i) (y : W.H j) :
    t.conn hk (r.cup e x y) = p.cup (by omega) (s.conn hi x) y :=
  (s.ab.single 0).rg.δ_pair_left (t.ab.single 0).rg _ _ _
    (p.maps_rg_left q f a h) (q.maps_rg_left r g b l) e hi hk x y

variable (M)

def cupPair : M.Pairing R.self M := (Pairing.smul M).flip

def cup (e : i+j=k) : M.H i →+ R.self.H j →+ M.H k := M.cupPair.cup e

lemma cup_assoc {ij jk n : ℤ} (h : i+j=ij) (g : j+k=jk) (e : ij+k=n)
    (x : M.H i) (y : R.self.H j) (z : R.self.H k) :
    M.cup e (M.cup h x y) z = M.cup (by omega) x (R.self.cup g y z) :=
  M.cupPair.cup_assoc M.cupPair R.self.cupPair M.cupPair
    (fun _ x y z => smul_smul z y x) h g e x y z

lemma cup_comm (e : i+j=k) (x : R.self.H i) (y : R.self.H j) :
    R.self.cup e x y = Cx.sign (i*j) • R.self.cup (by omega) y x := by
  have h : R.self.cupPair.flip = R.self.cupPair := by
    apply Pairing.ext
    funext p
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    exact mul_comm (a : R p) (b : R p)
  simpa only [h,cup] using R.self.cupPair.flip_cup e x y

lemma cup_hZero_right (x : M.H i) (y : R.Sections) :
    M.cup (add_zero i) x (R.self.hZero y) = (M.smulEnd y).H i x :=
  M.cupPair.cup_hZero_right y _ (fun _ _ => rfl) _

@[simp] lemma cup_one (x : M.H i) :
    M.cup (add_zero i) x (R.self.hZero (1 : R.Sections)) = x := by
  rw [cup_hZero_right]
  rw [show M.smulEnd 1 = .id M from ?_, Hom.id_H]; rfl
  ext p a
  exact one_smul (R p) a

@[simp] lemma one_cup (x : R.self.H i) :
    R.self.cup (zero_add i) (R.self.hZero (1 : R.Sections)) x = x := by
  rw [cup_comm, cup_one]
  simp

section
variable {A : Type*} [CommRing A] (α : A →+* R.Sections)

lemma cup_smul_left (e : i+j=k) (a : A) (x : M.H i) (y : R.self.H j) :
    letI := M.scalar α
    M.cup e (a • x) y = a • M.cup e x y :=
  M.cupPair.cup_smul_left α e a x y

lemma cup_smul_right (e : i+j=k) (a : A) (x : M.H i) (y : R.self.H j) :
    letI := M.scalar α
    letI := R.self.scalar α
    M.cup e x (a • y) = a • M.cup e x y :=
  M.cupPair.cup_smul_right α e a x y

lemma cup_scalar (a : A) (x : M.H i) :
    letI := M.scalar α
    M.cup (add_zero i) x (R.self.hZero (α a)) = a • x :=
  (M.cup_hZero_right x _).trans (smulEnd_H α a _ x)

lemma scalar_cup (a : A) (x : R.self.H i) :
    letI := R.self.scalar α
    R.self.cup (zero_add i) (R.self.hZero (α a)) x = a • x := by
  let := R.self.scalar α
  rw [cup_comm,cup_scalar]
  simp

end

variable {M}

lemma Map.H_cup {f : Geom T S} {φ : RingSh.Map f R V} {M' : ModSh V}
    (a : Map φ M M') (e : i+j=k) (x : M.H i) (y : R.self.H j) :
    a.H k (M.cup e x y) = M'.cup e (a.H i x) (φ.toMod.H j y) :=
  M.cupPair.arrow_cup _ _ _ _ (fun _ x y => (a _).map_smulₛₗ y x) _ _ _

lemma Hom.H_cup (a : M.Hom N)
    (e : i+j=k) (x : M.H i) (y : R.self.H j) :
    a.H k (M.cup e x y) = N.cup e (a.H i x) y := by
  have h := M.cupPair.map_cup N.cupPair a (.id _) a
    (fun _ x y => (a _).map_smul y x) e x y
  rw [Hom.id_H] at h
  exact h

lemma ShortExact.conn_cup {f : M.Hom N} {g : N.Hom P}
    (s : ShortExact f g) {i' k' : ℤ} (e : i+j=k) (hi : i+1=i') (hk : k+1=k')
    (x : P.H i) (y : R.self.H j) :
    s.conn hk (P.cup e x y) = M.cup (by omega) (s.conn hi x) y :=
  s.conn_pair_cup s M.cupPair N.cupPair P.cupPair
    (fun _ x y => (f _).map_smul y x) (fun _ x y => (g _).map_smul y x)
    e hi hk x y

end OAI.NumberTheory.Transcendence.ModSh
