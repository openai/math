module
public import OAI.NumberTheory.BSD.C11.G.Cross.API
public import OAI.NumberTheory.BSD.C11.G.Cross.Presentation
import OAI.NumberTheory.BSD.AG.Rel.Linear

/-!
# Relative hit arguments and conversion to path API
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped Classical AuxFast Matrix
local notation "k" => Kalg

variable {ι : Type}

/-! ## Sample fiber coordinates -/
section
variable [Fintype ι] {u w : ι → ℤ}

namespace Paths
variable (P : Paths w)

def coords : Fib P.Base ≃ₗ[k] (P.Samples → k) :=
  Cross.coords (fun s => taut (P.z s))

def table (H : P.Twist) (y : (pow ι).K) (v : Fib (P.Sec H)) : Table P.m :=
  row (fun i => testLine (P.t i) w (H i)) y v

lemma coords_read {H : P.Twist} (h : ∀ i, Rigid (H i)) (y v) :
    P.coords (fib (P.read H) y v) = sample P.samples (P.table H y v) := by
  funext s
  refine (congrFun (fib_square (P.proj_read H s) y v) ()).trans ?_
  let f := readVB (P.t s.1) w (H s.1) s.2.val
  let g := VB.proj (P.test H) s.1
  refine (congrFun (fib_comp_apply f g y v) ()).trans ?_
  exact fib_readVB _ _ _ (h _) s.2.val y _ ()

end Paths

lemma Hit.coords_wire {P : Paths u} {N : Paths w} (j : Hit P N) (y v t) :
    N.coords (fib j.wire y v) t = (j.cell t).elim 0 (P.coords v) := by
  refine (congrFun (fib_square (j.proj_wire t) y v) ()).trans ?_
  cases h : j.cell t
  · rfl
  · rw [Option.elim_some, fib_comp_apply, fib_lineCast (congrArg taut (j.spec h))]
    rfl

end

namespace Rack
variable {p : Vec} {m : ℕ} (R : Rack p m)
variable (C : Matrix ι (Fin 2) ℤ) (S : Fin m → Finset Tors)

def paths : Paths (C *ᵥ p) where
  m := m
  t i j := ∑ l, C j l • R.t i l
  samples := S

set_option backward.isDefEq.respectTransparency false in
lemma paths_track (i) :
    track ((R.paths C S).t i) (C *ᵥ p) = (Map.lin C).comp (R.grid.path i) := by
  rw [track, Grid.path, Map.lin_col]
  rw [show R.grid.t i = surf.pt (R.t i) from rfl, Map.Acts.lin C (R.t i)]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma paths_z (s : Sample S) :
    (pow ι).pt ((R.paths C S).z s) = Map.lin C (R.grid.mark s) := by
  rw [Paths.z, ← acts_track, paths_track]
  rfl

def twist (B : Line surf.sp) : (R.paths C S).Twist :=
  fun i => B.pull (R.grid.path i).hom

lemma twist_adjust (B : Line surf.sp) (U : Line (pow ι).sp) :
    R.twist C S (B + U.pull (Map.lin C).hom) =
      (R.paths C S).adjust (R.twist C S B) U := by
  funext i
  rw [Paths.adjust_apply, twist, twist, paths_track, Line.add_pull]
  rw [Map.comp_hom, Line.pull_comp]

variable [Fintype ι] [Absolute] [Relative]
variable {B : Line surf.sp} {A : Mat}

set_option backward.isDefEq.respectTransparency false in
lemma pieces
    (h : ∀ y, Form' (fiber (queryLine (Map.lin C) B) y) A) (hp : 0 < form A p) :
    Pieces (R.grid.rail (pow ι)) (queryLine (Map.lin C) B)
      ((R.paths C S).Sec (R.twist C S B))
      ((R.paths C S).table (R.twist C S B)) := by
  refine R.grid.sec_pieces h hp _ (fun i => ?_)
  rw [testLine, paths_track, Grid.restrict, queryLine_restrict]
  rfl

lemma read_inj [Tors.PtAPI]
    (h : ∀ y, Form' (fiber (queryLine (Map.lin C) B) y) A)
    (hg : (R.paths C S).Good (R.twist C S B) (form A p)) :
    ((R.paths C S).read (R.twist C S B)).Inj := by
  have hp := R.pieces C S h hg.pos
  refine Relative.inj fun y v w e => hp.inj y ?_
  have he := congrArg (R.paths C S).coords e
  have hr := (R.paths C S).coords_read (fun i => (hg.deg i).rigid) y
  rw [hr, hr] at he
  exact Grid.pieces_eq (h y) hg.large (hp.mem y v) (hp.mem y w) he

end Rack

/-! ## The relative hit argument -/
namespace Net.Fits

variable {Y : Shape} [Good Y] [Absolute] [Relative] [Basic] [MulFib]
variable [Curve.CoordAPI] [Curve.ThetaAPI] [Tors.PtAPI]
variable {p q : Bool → Vec} {R : Net p q} {A : Mat}
variable {L J : Line (Y ×ₛ surf).sp} {E : Bool → VB Y.sp} {W : VB Y.sp}
variable {u : (a : Bool) → Y.K → Fib (E a) → Table R.m}

/-- Aligned presentations from positive pieces. -/
structure Aligned (R : Net p q) (L : Line (Y ×ₛ surf).sp)
    (u : (a : Bool) → Y.K → Fib (E a) → Table R.m)
    (g : (a : Bool) → E a ⟶ᵥ W) : Prop where
  pres (a) : Pres ((R.pg a).rail Y) L (g a) (u a)
  aligned (y v w) : fib (g false) y v = fib (g true) y w →
    (R.pg false).Match (R.pg true) (fiber L y) (u false y v) (u true y w)

lemma align (hr : R.Fits A) (h : ∀ y, Form' (fiber L y) A)
    (hp : ∀ a, Pieces ((R.pg a).rail Y) L (E a) (u a))
    (hm : Middle ((R.pg true).rail Y) L W) : ∃ g : (a : Bool) → E a ⟶ᵥ W, Aligned R L u g := by
  have hv a := (hr.gp a).valid Y
  obtain ⟨f,hf⟩ := hm.present (hp false) (hv false) (hv true) hr.cross h (hr.rise _) (hr.rise _)
  obtain ⟨g,hg,e⟩ := hf.align (hp true) (hv false) (hv true) hr.cross h (hr.rise _) (hr.rise _)
  exact ⟨Bool.rec f g, Bool.rec hf hg, fun y v w => (e y v w).mp⟩

variable {g : (a : Bool) → E a ⟶ᵥ W} {b : Bool}
variable {N T K : VB Y.sp} {un : Y.K → Fib N → Table R.n}
variable {r : N ⟶ᵥ T} {z : T ⟶ᵥ K}

/-- Descend the hits from the two positive frames to this negative frame. -/
lemma into (hr : R.Fits A) (h : ∀ y, Form' (fiber L y) A)
    (hj : ∀ y, fiber J y = R.joint (fiber L y))
    (ha : Aligned R L u g)
    (hn : Pieces ((R.ng b).rail Y) J N un)
    (coords : Fib T ≃ₗ[k] (Sample (R.sn b) → k))
    (hz : VB.SES r z)
    (hrd : ∀ y v, coords (fib r y v) = sample (R.sn b) (un y v))
    (w : (a : Bool) → E a ⟶ᵥ T)
    (hw : ∀ a y v, coords (fib (w a) y v) = R.castHit a b (u a y v)) :
    ∃ i : W ⟶ᵥ K, i.Inj ∧ ∀ a, z.comp (w a) = i.comp (g a) := by
  have zero (y t) : fib z y t = 0 ↔
      coords t ∈ ((R.ng b).pieces (R.joint (fiber L y))).map (sample (R.sn b)) := by
    rw [fib_zero_iff hz, ← hj]
    constructor
    · rintro ⟨v,rfl⟩
      rw [hrd]
      exact ⟨_,hn.mem y v,rfl⟩
    · rintro ⟨d,hd,e⟩
      obtain ⟨v,rfl⟩ := hn.onto y hd
      exact ⟨v, coords.injective ((hrd y v).trans e)⟩
  have hp := ha.pres false
  obtain ⟨i,hi,e⟩ := descend_inj hp.surj (z.comp (w false)) (by
    intro y v
    rw [fib_comp_apply, zero, hw, hp.ker]
    exact hr.castHit_kernel (h y) b (hp.mem y v))
  refine ⟨i,hi,?_⟩
  rintro (_|_)
  · exact e.symm
  refine Relative.ext fun y v => ?_
  obtain ⟨v',hv⟩ := fib_surj hp.surj y (fib (g true) y v)
  rw [fib_comp_apply, fib_comp_apply, ← hv, fib_square e, fib_comp_apply, eq_comm,
    ← sub_eq_zero, ← map_sub, zero, map_sub, hw, hw]
  exact hr.castHit_diff b (ha.aligned y v' v hv)

end Net.Fits

/-! ## Building the plan -/

namespace Net
variable (v : Bool → Bool → Vec) (R : Net (v true) (v false))
variable (C : Matrix ι (Fin 2) ℤ)

def degree (A : Mat) : Bool → Bool → ℤ
  | true, a => form A (v true a)
  | false, b => R.dn A b

lemma degree_add (A T : Mat) :
    R.degree v (A + T) = fun pos a => R.degree v A pos a + form T (v pos a) := by
  funext pos a
  cases pos
  · exact R.dn_add A T a
  · exact form_add A T _

variable [Tors.PtAPI]

def plan : Plan (fun pos a => C *ᵥ v pos a) where
  path := Bool.rec (fun b => (R.N b).paths C (R.sn b)) (fun a => (R.P a).paths C (R.sp a))
  hit a b := ⟨R.hit a b, by
    intro t s h
    have he := ((R.P a).paths_z C (R.sp a) s).trans
      ((congrArg (Map.lin C) (hit_spec h)).trans ((R.N b).paths_z C (R.sn b) t).symm)
    exact funext fun i => Tors.pt_injective (congrFun he i)⟩

def twist (B : Line surf.sp) : (R.plan v C).Twist :=
  Bool.rec (fun b => (R.N b).twist C (R.sn b) (R.joint B))
    (fun a => (R.P a).twist C (R.sp a) B)

lemma twist_adjust (B : Line surf.sp) (U : Line (pow ι).sp) :
    R.twist v C (B + U.pull (Map.lin C).hom) =
      (R.plan v C).adjust (R.twist v C B) U := by
  funext pos a
  cases pos
  · change (R.N a).twist C (R.sn a) (R.joint _) = _
    rw [joint, add_right_comm B, add_right_comm _ (Line.pull _ _)]
    exact (R.N a).twist_adjust C (R.sn a) (R.joint B) U
  · exact (R.P a).twist_adjust C (R.sp a) B U

def jointMat (A : Mat) : Mat := A + toll (v true false) R.m + toll (v true true) R.m

variable [Fintype ι] [Absolute] [Relative] [Basic] [Curve.CoordAPI] [Curve.ThetaAPI] [MulFib]
variable {R C} {A : Mat} {B : Line surf.sp} {W : VB (pow ι).sp}

lemma Fits.cert (hr : R.Fits A)
    (hg : ∀ pos a, ((R.plan v C).path pos a).Good (R.twist v C B pos a) (R.degree v A pos a))
    (h : ∀ y, Form' (fiber (queryLine (Map.lin C) B) y) A)
    (hm : Middle ((R.pg true).rail (pow ι)) (queryLine (Map.lin C) B) W) :
    Nonempty ((R.plan v C).Cert (R.twist v C B) W) := by
  let S := R.plan v C
  let H := R.twist v C B
  let L := queryLine (Map.lin C) B
  let J := queryLine (Map.lin C) (R.joint B)
  have hj (y) : fiber J y = R.joint (fiber L y) := by
    simp [J, L, fiber_queryLine, joint, add_assoc]
  have h' (y) : Form' (fiber J y) (R.jointMat v A) := by
    rw [hj]
    exact Absolute.step (Absolute.step (h y) _) _
  let r pos a := (S.path pos a).read (H pos a)
  let E pos a := (S.path pos a).Sec (H pos a)
  let u pos a := (S.path pos a).table (H pos a)
  have hi (pos a) : (r pos a).Inj := by
    cases pos
    · exact (R.N a).read_inj C (R.sn a) h' (hg false a)
    · exact (R.P a).read_inj C (R.sp a) h (hg true a)
  have hp (a) : Pieces ((R.pg a).rail (pow ι)) L (E true a) (u true a) :=
    (R.P a).pieces C (R.sp a) h (hr.rise a).pos
  have hn (b) : Pieces ((R.ng b).rail (pow ι)) J (E false b) (u false b) :=
    (R.N b).pieces C (R.sn b) h' (hr.dn_pos b)
  have hc (pos a) := (S.path pos a).coords_read (H := H pos a)
    (fun i => ((hg pos a).deg i).rigid)
  let w b a := (S.hit a b).wire.comp (r true a)
  have hw (b a y v) :
      (S.path false b).coords (fib (w b a) y v) = R.castHit a b (u true a y v) := by
    funext t
    dsimp only [w, r]
    rw [fib_comp_apply, Hit.coords_wire, hc]
    rfl
  obtain ⟨g,ha⟩ := hr.align h hp hm
  choose K z hz using fun b => Relative.coker (hi false b)
  choose i inj sq using fun b =>
    hr.into h hj ha (hn b) (S.path false b).coords (hz b) (hc false b) (w b) (hw b)
  exact ⟨⟨hi, g, fun a => (ha.pres a).surj, K, z, hz, i, inj, fun a b => sq b a⟩⟩

end Net
end OAI.NumberTheory.BSD.C11.G.Cross
