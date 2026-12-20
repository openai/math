module
public import OAI.NumberTheory.BSD.C11.G.Cross.Compare
public import OAI.NumberTheory.BSD.AG.Rel.Sec
public import OAI.NumberTheory.BSD.AG.VB.Pi
import OAI.NumberTheory.BSD.AG.VB.Triv

/-!
# Bundle lemmas for crossings
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom Function
open scoped Classical
open scoped AuxFast
local notation "k" => Kalg

variable {Y : Shape} {E F : VB Y.sp}

/-- Dependence on a bundle vector by a line-valued covector. -/
def Covar (E : VB Y.sp) (D : Line Y.sp) (a : Y.K → Fib E → k) : Prop :=
  ∃ u : E ⟶ᵥ D.vb, ∀ y v, fib u y v () = a y v

namespace Covar
variable {D D' : Line Y.sp} {a b : Y.K → Fib E → k}

lemma congr (h : Covar E D a) (he : ∀ y v, a y v = b y v) : Covar E D b :=
  (funext fun y => funext (he y)) ▸ h

lemma pull {Z : Shape} (h : Covar E D a) (f : Map Z Y) :
    Covar (E.pull f.hom) (D.pull f.hom) (fun z => a (f z)) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u.pull f.hom, fun z v => hu (f z) v⟩

lemma comp (h : Covar E D a) (f : F ⟶ᵥ E) :
    Covar F D (fun y v => a y (fib f y v)) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u.comp f, fun y v => by rw [fib_comp_apply, hu]⟩

lemma mul_left (h : Covar E D a) {s} (hs : s ∈ Γ' (D' - D)) :
    Covar E D' (fun y v => s y * a y v) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨t,ht,rfl⟩ := hs
  refine ⟨(Line.hom ht).comp u, fun y v => ?_⟩
  beta_reduce
  rw [fib_comp_apply, ← hu]
  have := (Line.hom ht).fiber_scalar (Y.point y) (fib u y v)
  rw [Line.hom_scalar] at this
  exact this

lemma mul (h : Covar E D a) {s} (hs : s ∈ Γ' D') :
    Covar E (D + D') (fun y v => a y v * s y) :=
  (h.mul_left (s := s) (by rwa [add_sub_cancel_left])).congr (fun _ _ => mul_comm ..)

lemma zero : Covar E D (fun _ _ => 0) :=
  ⟨0, fun _ _ => rfl⟩

lemma add (h : Covar E D a) (h' : Covar E D b) :
    Covar E D (fun y v => a y v + b y v) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨u',hu'⟩ := h'
  refine ⟨u + u', fun y v => ?_⟩
  rw [fib_add, LinearMap.add_apply, Pi.add_apply, hu, hu']

lemma sum {I : Type} {a : I → Y.K → Fib E → k}
    (h : ∀ i, Covar E D (a i)) (s : Finset I) :
    Covar E D (fun y v => ∑ i ∈ s, a i y v) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (E := E) (D := D))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Covar

/-! ## Peeling the coordinates off a bundle of lines -/

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Tuple (D : I → Line Y.sp) := VB.pi fun i => (D i).vb

def coords (D : I → Line Y.sp) : Fib (Tuple D) ≃ₗ[k] (I → k) where
  toFun v i := v ⟨i,()⟩
  invFun w z := w z.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coords_apply {D : I → Line Y.sp} (v : Fib (Tuple D)) (i) :
    coords D v i = v ⟨i,()⟩ := rfl

lemma coord (D : I → Line Y.sp) (i) :
    Covar (Tuple D) (D i) (fun _ v => coords D v i) :=
  ⟨VB.proj (fun j => (D j).vb) i, fun _ _ => rfl⟩

lemma package (D : I → Line Y.sp) (a : Y.K → Fib E → I → k)
    (h : ∀ i, Covar E (D i) (fun y v => a y v i)) :
    ∃ f : E ⟶ᵥ Tuple D, ∀ y v, coords D (fib f y v) = a y v := by
  choose u hu using h
  exact ⟨VB.Hom.pi u, fun y v => funext fun i => hu i y v⟩

abbrev Repeat (D : Line Y.sp) (I : Type) [Fintype I] [DecidableEq I] :=
  Tuple (fun _ : I => D)

lemma repeat_covar (D : Line Y.sp) (f : (I → k) →ₗ[k] k) :
    Covar (Repeat D I) D (fun _ v => f (coords _ v)) := by
  have hi (i : I) : Covar (Repeat D I) D (fun _ v => coords _ v i * f (Pi.single i 1)) := by
    have := (coord (fun _ => D) i).mul (ΓOn.const id (f (Pi.single i 1)))
    rwa [add_zero] at this
  refine (Covar.sum hi Finset.univ).congr fun _ v => ?_
  conv => rhs; rw [pi_eq_sum_univ' (coords _ v)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => (map_smul f _ _).symm

lemma repeat_map (D : Line Y.sp) {J : Type} [Fintype J] [DecidableEq J]
    (f : (I → k) →ₗ[k] (J → k)) :
    ∃ u : Repeat D I ⟶ᵥ Repeat D J, ∀ y v, coords _ (fib u y v) = f (coords _ v) :=
  package (fun _ => D) _ (fun j => repeat_covar D ((LinearMap.proj j).comp f))

end OAI.NumberTheory.BSD.C11.G.Cross

/-! ## Relative geometry API used here -/
namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom Function
open scoped AuxFast
local notation "k" => Kalg

class Relative : Prop where
  curve {Y : Shape} [Good Y] {L : Line (Y ×ₛ M).sp} {d}
    (h : ∀ y, Deg' (fiber L y) d) (hd : 0 < d) : IsSec L
  surf_sec {Y : Shape} [Good Y] {L : Line (Y ×ₛ surf).sp} {A}
    (h : ∀ y, Form' (fiber L y) A) (hpd : A.PosDef) : IsSec L
  ext {Y : Shape} [Good Y] {E F : VB Y.sp} {f g : E ⟶ᵥ F}
    (h : ∀ y v, fib f y v = fib g y v) : f = g
  inj {Y : Shape} [Good Y] {E F : VB Y.sp} {f : E ⟶ᵥ F}
    (h : ∀ y, Injective (fib f y)) : f.Inj
  surj {Y : Shape} [Good Y] {E F : VB Y.sp} {f : E ⟶ᵥ F}
    (h : ∀ y, Surjective (fib f y)) : f.Surj
  coker {Y : Shape} [Good Y] {E F : VB Y.sp} {f : E ⟶ᵥ F} (h : f.Inj) :
    ∃ (Q : VB Y.sp) (q : F ⟶ᵥ Q), VB.SES f q
  desc {Y : Shape} [Good Y] {E F T : VB Y.sp} {q : E ⟶ᵥ F} (hq : q.Surj)
    (f : E ⟶ᵥ T) (h : ∀ y v, fib q y v = 0 → fib f y v = 0) :
    ∃ u : F ⟶ᵥ T, u.comp q = f
  lift {Y : Shape} [Good Y] {E F T : VB Y.sp} {i : F ⟶ᵥ T} (hi : i.Inj)
    (f : E ⟶ᵥ T) (h : ∀ y v, ∃ w, fib i y w = fib f y v) :
    ∃ u : E ⟶ᵥ F, i.comp u = f

/-! ## Fiber tricks -/
variable {Y : Shape} {E F T : VB Y.sp}

lemma fib_inj {f : E ⟶ᵥ F} (h : f.Inj) (y) : Injective (fib f y) := h (Y.point y)

lemma fib_surj {f : E ⟶ᵥ F} (h : f.Surj) (y) : Surjective (fib f y) := h (Y.point y)

lemma fib_zero_iff {f : E ⟶ᵥ F} {g : F ⟶ᵥ T} (h : VB.SES f g) (y v) :
    fib g y v = 0 ↔ ∃ u, fib f y u = v :=
  h.exact (Y.point y) v

lemma fib_square {f : E ⟶ᵥ F} {g : F ⟶ᵥ T} {h : E ⟶ᵥ T}
    (e : g.comp f = h) (y v) : fib g y (fib f y v) = fib h y v := by
  rw [← fib_comp_apply, e]

variable [Relative] [Good Y]

lemma inj_of_zero (f : E ⟶ᵥ F) (h : ∀ y v, fib f y v = 0 → v = 0) : f.Inj :=
  Relative.inj fun y => (injective_iff_map_eq_zero _).mpr (h y)

/-- Descend and detect injectivity by matching kernels. -/
lemma descend_inj {q : E ⟶ᵥ F} (hq : q.Surj)
    (f : E ⟶ᵥ T) (h : ∀ y v, fib f y v = 0 ↔ fib q y v = 0) :
    ∃ u : F ⟶ᵥ T, u.Inj ∧ u.comp q = f := by
  obtain ⟨u,hu⟩ := Relative.desc hq f (fun y v => (h y v).mpr)
  refine ⟨u, inj_of_zero _ (fun y w hw => ?_), hu⟩
  obtain ⟨v,rfl⟩ := fib_surj hq y w
  exact (h y v).mp ((fib_square hu y v).symm.trans hw)

variable {L R : VB Y.sp}

/-- Comparison criterion for quotients. Insert both into a common target. -/
lemma compare {p : E ⟶ᵥ L} {q : F ⟶ᵥ R} (hp : p.Surj) (hq : q.Surj)
    (f : E ⟶ᵥ T) (g : F ⟶ᵥ T)
    (hf : ∀ y v, fib f y v = 0 ↔ fib p y v = 0)
    (hg : ∀ y w, fib g y w = 0 ↔ fib q y w = 0)
    (h₁ : ∀ y v, ∃ w, fib f y v = fib g y w)
    (h₂ : ∀ y w, ∃ v, fib f y v = fib g y w) :
    ∃ e : L ≃ᵥ R, ∀ y v w,
      fib e.hom y (fib p y v) = fib q y w ↔ fib f y v = fib g y w := by
  obtain ⟨i,hi,hpi⟩ := descend_inj hp f hf
  obtain ⟨j,hj,hqj⟩ := descend_inj hq g hg
  obtain ⟨a,ha⟩ := Relative.lift hj i (by
    intro y l
    obtain ⟨v,rfl⟩ := fib_surj hp y l
    obtain ⟨w,e⟩ := h₁ y v
    exact ⟨fib q y w, by rw [fib_square hpi, fib_square hqj, e]⟩)
  obtain ⟨b,hb⟩ := Relative.lift hi j (by
    intro y r
    obtain ⟨w,rfl⟩ := fib_surj hq y r
    obtain ⟨v,e⟩ := h₂ y w
    exact ⟨fib p y v, by rw [fib_square hpi, fib_square hqj, e]⟩)
  have ba : b.comp a = L.id :=
    hi.cancel (by rw [← VB.Hom.assoc, hb, ha, VB.Hom.comp_id])
  have ab : a.comp b = R.id :=
    hj.cancel (by rw [← VB.Hom.assoc, ha, hb, VB.Hom.comp_id])
  refine ⟨⟨a,b,ba,ab⟩, fun y v w => ?_⟩
  change fib a y _ = _ ↔ _
  rw [← (fib_inj hj y).eq_iff, fib_square ha, fib_square hpi, fib_square hqj]

end OAI.NumberTheory.BSD.C11.G.Cross

/-! ## Families of parametrized grids -/
namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

variable {Y X : Shape} {p : Vec} {m : ℕ}

/-- Family of grids over Y, with geometric incidence and cutting data. -/
structure Rail (Y : Shape) (p : Vec) (m : ℕ) where
  grid : Y.K → Grid p m
  atU : Fin m → M.K → Map Y surf
  cut : Line (Y ×ₛ surf).sp

namespace Rail

def flag (r : Rail Y p m) (i : Fin m) (x : M.K) : Map Y (Y ×ₛ surf) := Map.id.pair (r.atU i x)

def target (r : Rail Y p m) (L : Line (Y ×ₛ surf).sp) (i : Fin m) (x : M.K) : Line Y.sp :=
  L.pull (r.flag i x).hom

structure Valid (r : Rail Y p m) : Prop where
  good (y) : (r.grid y).Good
  at_eq (y i x) : r.atU i x y = (r.grid y).path i x
  cut_eq (y) : fiber r.cut y = (r.grid y).cut
  trivial (i x) : r.target r.cut i x = 0
  z_mem : (fun p => (r.grid p.1).z p.2) ∈ Γ' r.cut

end Rail

lemma fiber_add (L D : Line (Y ×ₛ X).sp) (y) :
    fiber (L + D) y = fiber L y + fiber D y :=
  Line.add_pull ..

lemma fiber_snd (D : Line X.sp) (y : Y.K) :
    fiber (D.pull Map.snd.hom) y = D := by
  rw [fiber, ← Line.pull_comp, ← Map.comp_hom, Map.snd_pair, Map.id_hom, Line.pull_id]

def Grid.rail (G : Grid p m) (Y : Shape) : Rail Y p m where
  grid _ := G
  atU i x := Map.const (G.path i x)
  cut := G.cut.pull Map.snd.hom

lemma Grid.Good.valid [Curve.CoordAPI] [Curve.ThetaAPI] {G : Grid p m} (hg : G.Good) (Y : Shape) :
    (G.rail Y).Valid := by
  refine ⟨fun _ => hg, fun y i x => Map.const_apply _ _, fun y => fiber_snd G.cut y, ?_,
    Γ'.pull G.z_mem Map.snd⟩
  intro i x
  change (G.cut.pull Map.snd.hom).pull (Map.id.pair (.const (G.path i x))).hom = 0
  rw [← Line.pull_comp, ← Map.comp_hom, Map.snd_pair, G.rigid_cut.pull_const]

def plus (g : Map Y surf) : Map (Y ×ₛ surf) surf := Map.snd + g.comp Map.fst

lemma fiber_plus (L : Line surf.sp) (g : Map Y surf) (y) :
    fiber (L.pull (plus g).hom) y = L.pull (Map.id + Map.const (g y)).hom := by
  rw [fiber, ← Line.pull_comp, ← Map.comp_hom]
  simp [plus, Map.add_comp, Map.comp_assoc]

namespace Grid

def move (G : Grid p m) (g : Map Y surf) : Rail Y p m where
  grid y := G.shift (g y)
  atU i x := Map.const (G.path i x) - g
  cut := G.cut.pull (plus g).hom

lemma move_flag (G : Grid p m) (g : Map Y surf) (i x) :
    (plus g).comp ((G.move g).flag i x) = Map.const (G.path i x) := by
  simp [plus, Map.add_comp, Map.comp_assoc, Rail.flag, move]

lemma move_target {D : Line surf.sp} (hd : Rigid D)
    (G : Grid p m) (g : Map Y surf) (i x) :
    (G.move g).target (D.pull (plus g).hom) i x = 0 := by
  rw [Rail.target, ← Line.pull_comp, ← Map.comp_hom, move_flag, hd.pull_const]

lemma Good.move_valid [Curve.CoordAPI] [Curve.ThetaAPI] [Basic]
    {G : Grid p m} (hg : G.Good) (g : Map Y surf) : (G.move g).Valid := by
  refine ⟨fun y => hg.shift (g y), ?_, fun y =>
    (fiber_plus G.cut g y).trans (cut_shift G _).symm, move_target G.rigid_cut G g, ?_⟩
  · intro y i x
    simp only [move, Map.sub_apply, Map.const_apply, path_shift]
  · suffices (fun p : (Y ×ₛ surf).K => ((G.move g).grid p.1).z p.2) =
        (fun p => G.z (plus g p)) by
      rw [this]
      exact Γ'.pull G.z_mem (plus g)
    funext p
    simp [move, z_shift, plus]

end Grid

namespace Rail
variable (r : Rail Y p m)

lemma target_add (L D : Line (Y ×ₛ surf).sp) (i x) :
    r.target (L + D) i x = r.target L i x + r.target D i x :=
  Line.add_pull ..

variable {r}

lemma Valid.flag (h : r.Valid) (y i x) :
    r.flag i x y = (y, (r.grid y).path i x) := by
  rw [Rail.flag, Map.pair_apply, Map.id_apply, h.at_eq]

end Rail

variable {E W : VB Y.sp}

/-- A bundle E of local pieces, identified by evaluations. -/
structure Pieces (r : Rail Y p m) (L : Line (Y ×ₛ surf).sp) (E : VB Y.sp)
    (u : Y.K → Fib E → Table m) : Prop where
  mem (y v) : u y v ∈ (r.grid y).pieces (fiber L y)
  onto (y) {a} : a ∈ (r.grid y).pieces (fiber L y) → ∃ v, u y v = a
  inj (y) : Function.Injective (u y)
  covar (i x) : Covar E (r.target L i x) (fun y v => u y v i x)

/-- Presentation of a middle W. -/
structure Pres (r : Rail Y p m) (L : Line (Y ×ₛ surf).sp)
    (q : E ⟶ᵥ W) (u : Y.K → Fib E → Table m) : Prop extends Pieces r L E u where
  surj : q.Surj
  ker (y v) : fib q y v = 0 ↔ u y v ∈ (r.grid y).exts (fiber L y)

/-- W is a middle bundle in this gauge and positive direction. -/
def Middle (r : Rail Y p m) (L : Line (Y ×ₛ surf).sp) (W : VB Y.sp) : Prop :=
  ∃ (E : VB Y.sp) (q : E ⟶ᵥ W), ∃ u, Pres r L q u

variable {r : Rail Y p m} {L : Line (Y ×ₛ surf).sp} {u : Y.K → Fib E → Table m}
variable {q : E ⟶ᵥ W}

def Pieces.linear (h : Pieces r L E u) (y : Y.K) : Fib E →ₗ[k] Table m where
  toFun := u y
  map_add' v w := by
    funext i x
    obtain ⟨f,hf⟩ := h.covar i x
    change u y (v + w) i x = u y v i x + u y w i x
    beta_reduce at hf
    rw [← hf, ← hf, ← hf, map_add, Pi.add_apply]
  map_smul' a v := by
    funext i x
    obtain ⟨f,hf⟩ := h.covar i x
    change u y (a • v) i x = a • u y v i x
    beta_reduce at hf
    rw [← hf, ← hf, map_smul, Pi.smul_apply]

lemma Pieces.zero (h : Pieces r L E u) (y) : u y 0 = 0 := map_zero (h.linear y)

lemma Pres.middle (h : Pres r L q u) : Middle r L W :=
  ⟨_, _, _, h⟩

/-- Dimension of a quotient presented by pieces and their subspace of extensions. -/
private lemma present_dim {R V P Q : Type*} [Field R]
    [AddCommGroup V] [AddCommGroup P] [AddCommGroup Q] [Module R V] [Module R P] [Module R Q]
    {S T : Submodule R V} {a b : ℤ}
    (hs : Dim R S a) (ht : Dim R T b) (hst : S ≤ T)
    (f : P →ₗ[R] V) (hf : ∀ v, f v ∈ T) (ho : ∀ x ∈ T, ∃ v, f v = x)
    (hi : Function.Injective f) (g : P →ₗ[R] Q) (hg : Function.Surjective g)
    (he : ∀ v, g v = 0 ↔ f v ∈ S) : Dim R Q (b - a) := by
  have hbij (S' : Submodule R V) (P' : Submodule R P)
      (le : S' ≤ T) (h : ∀ v, v ∈ P' ↔ f v ∈ S') : Nonempty (P' ≃ₗ[R] S') := by
    refine ⟨LinearEquiv.ofBijective ((f.domRestrict P').codRestrict S'
      (fun v => (h v).mp v.property)) ⟨?_, ?_⟩⟩
    · intro v w e
      exact Subtype.ext (hi (congrArg Subtype.val e))
    · rintro ⟨x,hx⟩
      obtain ⟨v,rfl⟩ := ho x (le hx)
      exact ⟨⟨v,(h v).mpr hx⟩, rfl⟩
  obtain ⟨es⟩ := hbij S (LinearMap.ker g) hst he
  obtain ⟨et⟩ := hbij T ⊤ le_rfl (fun v => ⟨fun _ => hf v, fun _ => trivial⟩)
  have hd := (ht.equiv et.symm).image_dim g (b := a) (by
    rw [top_inf_eq]; exact hs.equiv es.symm)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr hg] at hd
  exact hd.equiv (LinearEquiv.ofTop _ rfl)

lemma Middle.rank [Basic] [Curve.CoordAPI] [Absolute] (hm : Middle r L W) (hr : r.Valid)
    (y) {A} (h : Form' (fiber L y) A) (ha : Rise A p m) :
    (W.rank : ℤ) = -A.det := by
  obtain ⟨E,q,u,hp⟩ := hm
  have hd := present_dim ((hr.good y).pos_dim h ha)
    ((r.grid y).pieces_dim h ha.pos) ((r.grid y).exts_le _)
    (hp.linear y) (hp.mem y) (fun _ hx => hp.onto y hx) (hp.inj y)
    (fib q y) (fib_surj hp.surj y) (hp.ker y)
  rw [rank_eq_finrank, hd.eq]
  abel

lemma Pres.trans (h : Pres r L q u) {W' : VB Y.sp} (e : W ≃ᵥ W') :
    Pres r L (e.hom.comp q) u := by
  refine ⟨h.toPieces, e.bij.surj.comp h.surj, fun y v => ?_⟩
  rw [fib_comp_apply, map_eq_zero_iff _ (fib_inj e.bij.inj y), h.ker]

lemma Middle.gauge (h : Middle r L W) (hr : r.Valid)
    {L' : Line (Y ×ₛ surf).sp} (e : L.Iso L') : Middle r L' W := by
  obtain ⟨E,q,u,hp⟩ := h
  let g (y) : (fiber L y).Iso (fiber L' y) := e.pull _
  refine ⟨E,q,fun y v => (r.grid y).gauge (g y) (u y v),
    ⟨fun y v => Grid.gauge_pieces _ (hp.mem y v), ?_,
      fun y => (Equiv.injective _).comp (hp.inj y), ?_⟩,
    hp.surj, fun y v => (hp.ker y v).trans (Grid.gauge_exts _).symm⟩
  · intro y a ha
    obtain ⟨v,hv⟩ := hp.onto y (Grid.gauge_pieces (g y).symm ha)
    exact ⟨v, by rw [hv, ← Grid.gauge_symm, Equiv.apply_symm_apply]⟩
  · intro i x
    have hsec := Γ'.pull (ΓOn.mem e.isSection id) (r.flag i x)
    rw [Line.sub_pull] at hsec
    refine ((hp.covar i x).mul_left hsec).congr (fun y v => ?_)
    rw [Grid.gauge_apply, hr.flag]
    dsimp only [g]
    rw [Line.Iso.pull_val, atK_pull, Map.pair_apply, Map.const_apply, Map.id_apply]
    rfl

def bc {Z : Shape} (f : Map Z Y) (L : Line (Y ×ₛ X).sp) : Line (Z ×ₛ X).sp :=
  L.pull ((f.comp .fst).pair .snd).hom

lemma fiber_bc {Z : Shape} (f : Map Z Y) (L : Line (Y ×ₛ X).sp) (z) :
    fiber (bc f L) z = fiber L (f z) := by
  rw [fiber, bc, ← Line.pull_comp, ← Map.comp_hom,
    Map.pair_comp, Map.comp_assoc, Map.fst_pair, Map.snd_pair, Map.comp_const]
  rfl

lemma target_bc {Z : Shape} (f : Map Z Y) (L : Line (Y ×ₛ surf).sp)
    (G : Grid p m) (i x) :
    (G.rail Z).target (bc f L) i x = ((G.rail Y).target L i x).pull f.hom := by
  simp only [bc, Rail.target, Rail.flag, Grid.rail, ← Line.pull_comp, ← Map.comp_hom,
    Map.pair_comp, Map.comp_assoc, Map.fst_pair, Map.snd_pair, Map.comp_id, Map.id_comp,
    Map.const_comp]

lemma Middle.baseChange {G : Grid p m} (h : Middle (G.rail Y) L W)
    {Z : Shape} (f : Map Z Y) :
    Middle (G.rail Z) (bc f L) (W.pull f.hom) := by
  obtain ⟨E,q,u,hp⟩ := h
  refine ⟨E.pull f.hom, q.pull f.hom, fun z => u (f z),
    ⟨?_, ?_, fun z => hp.inj (f z), ?_⟩, hp.surj.pull _, ?_⟩
  · intro z v
    rw [fiber_bc]
    exact hp.mem _ _
  · intro z a
    rw [fiber_bc]
    exact hp.onto (f z)
  · intro i x
    rw [target_bc]
    exact (hp.covar i x).pull f
  · intro z v
    rw [fiber_bc, fib_pull_apply]
    exact hp.ker (f z) v

end OAI.NumberTheory.BSD.C11.G.Cross
