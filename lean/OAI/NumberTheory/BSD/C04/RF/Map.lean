module
public import OAI.NumberTheory.BSD.C04.RF.Defs
public import OAI.NumberTheory.BSD.C04.BDiag.Map
public import OAI.NumberTheory.BSD.C03.Strong.Place
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Restriction diagrams and arithmetic functors

* `F.RFProps V V' k`: hypotheses that transfer pre and full restriction
  families. For example for a strong extension (`k=1`), or tensoring by a
  neutral bundle.
* `BDiag.Pre.map`, `BDiag.Full.map`: transfer along `F.DLink`.
* `Bundle.Hom.Sharp.map`: sharpness for more general functors, e.g.
  tensor by **any** bundle.
* `BDiag.IsCross.map`: any arithmetic functor respecting the bare place.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage Obj Function

/-!
## Testing path relations

A law such as `RLaw` is a set of path relations. Accordingly to test the
law it suffices to show it satisfies all path relations universally implied
by that law. This gives a simple uniform mechanism to pass the law through
maps, products, subdiagrams and limits.

* `RLaw.of_paths`, `RadLaw.of_paths`. In particular tests by **any**
  other diagram satisfying the law suffice (e.g., the zero one).
* `Hom.paths_of_mono`, `Hom.paths_of_epi`: objectwise generic mono (epi)
  passes relations backward (forward).
-/

namespace OAI.NumberTheory.BSD.BDiag
open AC

variable {A : AC} {I : Type} {E : I → I → Type} {pr : Set Nat.Primes}

inductive Path {I : Type} (E : I → I → Type) : I → I → Type where
  | id (i) : Path E i i
  | edge {i j} (e : E i j) : Path E i j
  | comp {i j k} (q : Path E j k) (p : Path E i j) : Path E i k

def path (X : BDiag A E) : ∀ {i j}, Path E i j → (X.obj i ⟶ᵦ X.obj j)
  | _, _, .id i => (X.obj i).id
  | _, _, .edge e => X.map e
  | _, _, .comp q p => (path X q) ∘ᵦ (path X p)

@[simp] theorem path_id (X : BDiag A E) (i) : X.path (.id i) = (X.obj i).id := rfl

@[simp] theorem path_edge (X : BDiag A E) {i j} (e : E i j) :
    X.path (.edge e) = X.map e := rfl

@[simp] theorem path_comp (X : BDiag A E) {i j k} (q : Path E j k) (p : Path E i j) :
    X.path (.comp q p) = X.path q ∘ᵦ X.path p := rfl

namespace Hom

variable {X Y : BDiag A E} (f : X ⟶ᴰ Y)

theorem natural_path {i j} (p : Path E i j) :
    f.app j ∘ᵦ X.path p = Y.path p ∘ᵦ f.app i := by
  induction p with
  | id => simp
  | edge e => exact f.natural e
  | comp q p ihq ihp =>
    rw [path_comp, ← Bundle.Hom.comp_assoc, ihq, Bundle.Hom.comp_assoc, ihp,
      ← Bundle.Hom.comp_assoc, path_comp]

theorem paths_of_mono (h : ∀ i, Injective (f.app i).fiber)
    {i j} {p q : Path E i j} (e : Y.path p = Y.path q) : X.path p = X.path q := by
  apply Bundle.Hom.ext_fiber
  apply (Obj.Hom.cancel_left (h j)).mp
  exact congrArg Bundle.Hom.fiber (show f.app j ∘ᵦ X.path p = f.app j ∘ᵦ X.path q by
    rw [natural_path, natural_path, e])

theorem paths_of_epi (h : ∀ i, Surjective (f.app i).fiber)
    {i j} {p q : Path E i j} (e : X.path p = X.path q) : Y.path p = Y.path q := by
  apply Bundle.Hom.ext_fiber
  apply (Obj.Hom.cancel_right (h i)).mp
  exact congrArg Bundle.Hom.fiber (show Y.path p ∘ᵦ f.app i = Y.path q ∘ᵦ f.app i by
    rw [← natural_path, ← natural_path, e])

end Hom

theorem RadLaw.of_paths {X : RadDiag A pr}
    (h : ∀ {i j} (p q : Path (RadEdge pr) i j),
      (∀ {A : AC} {Y : RadDiag A pr}, Y.RadLaw → Y.path p = Y.path q) →
      X.path p = X.path q) : X.RadLaw where
  rad_id p a := h (.edge ⟨p,le_refl a⟩) (.id a) (fun hy => hy.rad_id p a)
  rad_comp p _ _ _ hab hbc :=
    h (.comp (.edge ⟨p,hbc⟩) (.edge ⟨p,hab⟩)) (.edge ⟨p,hab.trans hbc⟩)
      (fun hy => hy.rad_comp p hab hbc)
  rad_comm p q _ _ _ _ hab hbd hac hcd he :=
    h (.comp (.edge ⟨q,hbd⟩) (.edge ⟨p,hab⟩)) (.comp (.edge ⟨p,hcd⟩) (.edge ⟨q,hac⟩))
      (fun hy => hy.rad_comm p q hab hbd hac hcd he)

private def rowPath (r : Option Box) :
    ∀ {i j}, Path (RadEdge pr) i j → Path (REdge pr) ⟨r,i⟩ ⟨r,j⟩
  | _, _, .id _ => .id _
  | _, _, .edge e => .edge (.rad r e)
  | _, _, .comp q p => .comp (rowPath r q) (rowPath r p)

private theorem path_row (X : RDiag A pr) (r : Option Box) {i j} (p : Path (RadEdge pr) i j) :
    (X.row r).path p = X.path (rowPath r p) := by
  induction p with
  | id => rfl
  | edge => rfl
  | comp q p ihq ihp => rw [path_comp, rowPath, path_comp, ihq, ihp]

theorem RLaw.of_paths {X : RDiag A pr}
    (h : ∀ {i j} (p q : Path (REdge pr) i j),
      (∀ {A : AC} {Y : RDiag A pr}, Y.RLaw → Y.path p = Y.path q) →
      X.path p = X.path q) : X.RLaw := by
  have rowLaw (r : Option Box) : (X.row r).RadLaw := by
    apply RadLaw.of_paths
    intro i j p q e
    rw [path_row, path_row]
    apply h
    intro A Y hy
    rw [← path_row, ← path_row]
    apply e
    cases r
    · exact hy.tape_law
    · exact hy.slot_law _

  refine ⟨rowLaw none, fun B => rowLaw B, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun B w => h (.edge (.res (le_refl B) w)) (.id _) (fun hy => hy.res_id B w)
  · intro B C D he he' w
    exact h (.comp (.edge (.res he w)) (.edge (.res he' w)))
      (.edge (.res (he.trans he') w)) (fun hy => hy.res_comp he he' w)
  · intro B C he w
    exact h (.comp (.edge (.res he w)) (.edge (.eval B w))) (.edge (.eval C w))
      (fun hy => hy.res_eval he w)
  · intro B C he p a b hab
    exact h (.comp (.edge (.res he b)) (.edge (.rad B ⟨p,hab⟩)))
      (.comp (.edge (.rad C ⟨p,hab⟩)) (.edge (.res he a)))
      (fun hy => hy.res_rad he p hab)
  · intro B p a b hab
    exact h (.comp (.edge (.eval B b)) (.edge (.rad none ⟨p,hab⟩)))
      (.comp (.edge (.rad B ⟨p,hab⟩)) (.edge (.eval B a)))
      (fun hy => hy.eval_rad B p hab)

end OAI.NumberTheory.BSD.BDiag

/-! ## Restriction families -/

namespace OAI.NumberTheory.BSD
open AC

variable {A A' : AC} {pr : Set Nat.Primes}
variable {F : Map A A'} {k t : ℝ}

namespace AC.Map

/-- Hypotheses to transfer restriction families. -/
structure RFProps [A.Tensor] [A'.Tensor] (F : Map A A') (V : PlaceEnv A pr)
    (V' : PlaceEnv A' pr) (k : ℝ) : Prop where
  scales : F.G.Scales k
  degree : F.Degree k 0
  neutral {B B'} (l : F.Link B B') : B.Neutral → B'.Neutral
  place (p : pr) : F.BarePlaceLink (V.place p) (V'.place p)

namespace DLink

theorem rel_path {I : Type} {E : I → I → Type} {X : BDiag A E} {X' : BDiag A' E}
    (l : F.DLink X X') {i j} (p : BDiag.Path E i j) :
    (l.app i).relHom (l.app j) (X.path p) (X'.path p) := by
  induction p with
  | id i => exact (l.app i).obj.rel_id
  | edge e => exact l.arrow e
  | comp q p ihq ihp => exact ihq.obj.comp ihp.obj

theorem path_eq {I : Type} {E : I → I → Type} {X : BDiag A E} {X' : BDiag A' E}
    (l : F.DLink X X') {i j} {p q : BDiag.Path E i j}
    (h : X.path p = X.path q) : X'.path p = X'.path q := by
  rw [← (l.rel_path p).eq, ← (l.rel_path q).eq, h]

theorem rel_rad {T : RadDiag A pr} {T' : RadDiag A' pr}
    (l : F.DLink T T') (p : pr) {a b : ℝ} (h : a ≤ b) :
    (l.app a).relHom (l.app b) (T.rad p h) (T'.rad p h) := l.arrow _

variable {X : RDiag A pr} {X' : RDiag A' pr} (l : F.DLink X X')

abbrev tape (w : ℝ) : F.Link (X.tape w) (X'.tape w) := l.app (.tape w)
abbrev slot (B : Box) (w : ℝ) : F.Link (X.slot B w) (X'.slot B w) := l.app (.slot B w)

theorem rel_eval (B : Box) (w : ℝ) :
    (l.tape w).relHom (l.slot B w) (X.eval B w) (X'.eval B w) := l.arrow _

theorem rel_res {B C : Box} (h : C ≤ B) (w : ℝ) :
    (l.slot B w).relHom (l.slot C w) (X.res h w) (X'.res h w) := l.arrow _

theorem rel_trad (p : pr) {a b} (h : a ≤ b) :
    (l.tape a).relHom (l.tape b) (X.trad p h) (X'.trad p h) := l.arrow _

theorem rel_srad (B : Box) (p : pr) {a b} (h : a ≤ b) :
    (l.slot B a).relHom (l.slot B b) (X.srad B p h) (X'.srad B p h) := l.arrow _

abbrev row (r : Option Box) : F.DLink (X.row r) (X'.row r) where
  app w := l.app ⟨r,w⟩
  arrow e := l.arrow (.rad r e)

abbrev tapeRad : F.DLink X.tapeRad X'.tapeRad := l.row none
abbrev slotRad (B : Box) : F.DLink (X.slotRad B) (X'.slotRad B) := l.row B

include l

theorem rho_of_scales (hs : F.G.Scales k) : X'.rho = k * X.rho :=
  (l.tape 1).fiber.vol_of_scales hs

theorem rho_eq [F.G.Vol] : X'.rho = X.rho := (l.tape 1).rank_eq

end DLink

private theorem link_degree {X : A.C.Obj} {X' : A'.C.Obj}
    (hd : F.Degree k t) (l : F.C.Link X X') :
    A'.degree X' = k * A.degree X + t * X.vol :=
  (A'.degree_iso l.iso).symm.trans (hd.degree_obj X)

private theorem link_mass {B : A.Bundle} {B' : A'.Bundle}
    (hd : F.Degree k 0) (l : F.Link B B') :
    B'.mass = k * B.mass := by simpa using l.mass_degree hd

namespace DLink

variable {X : RDiag A pr} {X' : RDiag A' pr} (l : F.DLink X X')
include l

theorem kerMass_degree (hd : F.Degree k 0) (B : Box) (w : ℝ) :
    X'.kerMass B w = k * X.kerMass B w := by
  simpa [BDiag.kerMass] using link_degree hd ((l.tape w).obj.sub (l.rel_eval B w).obj.ker)

theorem kerMass_eq [F.PresDegree] (B : Box) (w : ℝ) :
    X'.kerMass B w = X.kerMass B w := by simpa using l.kerMass_degree F.degree B w

theorem evalLoss_degree (hd : F.Degree k 0) (B : Box) (w : ℝ) :
    X'.evalLoss B w = k * X.evalLoss B w := by
  unfold BDiag.evalLoss
  rw [mul_add, link_mass hd (l.slot B w), l.kerMass_degree hd]

theorem evalLoss_eq [F.PresDegree] (B : Box) (w : ℝ) :
    X'.evalLoss B w = X.evalLoss B w := by simpa using l.evalLoss_degree F.degree B w

end DLink

end AC.Map

variable {v : A.BarePlace} {v' : A'.BarePlace}

section Sharp

variable {B D : A.Bundle} {B' D' : A'.Bundle}
variable {l : F.Link B B'} {m : F.Link D D'} {f : B ⟶ᵦ D} {f' : B' ⟶ᵦ D'}

namespace AC.Map.Link.relHom

theorem redArrow (h : l.relHom m f f') (hv : F.BarePlaceLink v v') (s : ℝ) :
    (l.red hv s).relHom (m.red hv s) (f.red v s) (f'.red v' s) :=
  h.obj.quotMap (hv.ideal s l.obj) (hv.ideal s m.obj) (v.map_ideal_le _ _)

theorem red_zero (h : l.relHom m f f') (hv : F.BarePlaceLink v v') {s : ℝ}
    (hf : f.red v s = 0) : f'.red v' s = 0 :=
  (h.redArrow hv s).congr_eq ((l.red hv s).rel_zero _) hf

theorem drop_degree (h : l.relHom m f f') (hv : F.BarePlaceLink v v')
    (hd : F.Degree k t) (s : ℝ) :
    f'.drop v' s = k * f.drop v s := by
  have hh := Map.link_degree hd ((l.red hv s).sub (h.redArrow hv s).ker)
  rw [Cut.vol_sub, v.len_red, mul_zero, add_zero] at hh
  exact hh

theorem drop_eq [F.PresDegree] (h : l.relHom m f f') (hv : F.BarePlaceLink v v')
    (s : ℝ) : f'.drop v' s = f.drop v s := by simpa using h.drop_degree hv F.degree s

end AC.Map.Link.relHom

namespace AC.Bundle.Hom

private theorem mass_diff (l : F.Link B B') (m : F.Link D D')
    (hf : Bijective f.fiber) (hd : F.Degree k t) :
    D'.mass - B'.mass = k * (D.mass - B.mass) := by
  have he : B.rank = D.rank := Obj.Hom.vol_eq hf
  rw [l.mass_degree hd, m.mass_degree hd, he, add_sub_add_right_eq_sub, mul_sub]

theorem Sharp.map (hf : f.Sharp v) (h : l.relHom m f f')
    (hv : F.BarePlaceLink v v') (hd : F.Degree k t) : f'.Sharp v' where
  bijective := h.fiber.bijective hf.bijective
  tendsto := by
    rw [mass_diff l m hf.bijective hd, funext (h.drop_degree hv hd)]
    exact hf.tendsto.const_mul k

theorem Depth.map {lo hi : ℝ} (hf : f.Depth v lo hi) (h : l.relHom m f f')
    (hv : F.BarePlaceLink v v') (hd : F.Degree k t) : f'.Depth v' lo hi where
  toSharp := hf.toSharp.map h hv hd
  hi_nonneg := hf.hi_nonneg
  lo_zero := h.red_zero hv hf.lo_zero
  drop_hi := by rw [mass_diff l m hf.bijective hd, h.drop_degree hv hd, hf.drop_hi]

end AC.Bundle.Hom
end Sharp

variable {X : RDiag A pr} {X' : RDiag A' pr} {T : RadDiag A pr} {T' : RadDiag A' pr}

namespace AC.Map.DLink
variable (l : F.DLink X X')

section Joint
variable {ι : Type} [Finite ι]

theorem rel_jointFiber (B : ι → Box) (w : ℝ) :
    (l.tape w).fiber.relHom (.pi fun i => (l.slot (B i) w).fiber)
      (X.jointFiber B w) (X'.jointFiber B w) :=
  AddFun.Link.rel_pi fun i => (l.rel_eval (B i) w).fiber

theorem rel_jointRed (hv : F.BarePlaceLink v v') (s : ℝ) (B : ι → Box) (w : ℝ) :
    ((l.tape w).red hv s).relHom (.pi fun i => (l.slot (B i) w).red hv s)
      (X.jointRed v s B w) (X'.jointRed v' s B w) :=
  AddFun.Link.rel_pi fun i => (l.rel_eval (B i) w).redArrow hv s

end Joint

theorem rel_rad_desc (d : F.DLink T T') (p q : pr) {a b w : ℝ} (ha : a ≤ w) (hb : b ≤ w) :
    ((d.app a).obj.prod (d.app b).obj).relHom (d.app w).obj
      ((T.rad p ha).obj.desc (T.rad q hb).obj) ((T'.rad p ha).obj.desc (T'.rad q hb).obj) :=
  ((d.rel_rad p ha).obj.comp ((d.app a).obj.rel_fst (d.app b).obj)).add
    ((d.rel_rad q hb).obj.comp ((d.app a).obj.rel_snd (d.app b).obj))

end AC.Map.DLink

namespace BDiag

theorem RadLaw.map (h : T.RadLaw) (l : F.DLink T T') : T'.RadLaw :=
  .of_paths (fun _ _ e => l.path_eq (e h))

theorem RLaw.map (h : X.RLaw) (l : F.DLink X X') : X'.RLaw :=
  .of_paths (fun _ _ e => l.path_eq (e h))

theorem IsTape.map (h : T.IsTape) (l : F.DLink T T') (hs : F.G.Scales k)
    (hn : ∀ a, (T'.obj a).Neutral) : T'.IsTape where
  toRadLaw := h.toRadLaw.map l
  neutral := hn
  rank a := by
    have he (b) : (T'.obj b).rank = k * (T.obj b).rank := (l.app b).fiber.vol_of_scales hs
    rw [he a, he 1, h.rank a, ← mul_assoc]
  split hne _ _ _ ha hb he :=
    (l.rel_rad_desc _ _ _ _).bijective (h.split hne ha hb he)

theorem CanCross.map {s w : ℝ} {B C : Box}
    (h : X.CanCross v s B C w) (l : F.DLink X X') (hv : F.BarePlaceLink v v') :
    X'.CanCross v' s B C w :=
  ((l.rel_eval C w).redArrow hv s).le_ker ((l.rel_eval B w).redArrow hv s).ker h

theorem IsCross.map {s : ℝ} {B C : Box} {f}
    (h : X.IsCross v s B C f) (l : F.DLink X X') (hv : F.BarePlaceLink v v') :
    X'.IsCross v' s B C
      (fun w => ((l.slot B w).red hv s).map ((l.slot C w).red hv s) (f w)) := by
  have hr (w) := ((l.slot B w).red hv s).rel_map ((l.slot C w).red hv s) (f w)
  exact {
    eval w := ((hr w).comp ((l.rel_eval B w).redArrow hv s)).congr_eq
      ((l.rel_eval C w).redArrow hv s) (h.eval w)
    rad p a b hab := ((hr b).comp ((l.rel_srad B p hab).redArrow hv s)).congr_eq
      (((l.rel_srad C p hab).redArrow hv s).comp (hr a)) (h.rad p hab)
  }

theorem HasCross.map {s : ℝ} {B C : Box}
    (h : X.HasCross v s B C) (l : F.DLink X X') (hv : F.BarePlaceLink v v') :
    X'.HasCross v' s B C :=
  (IsCross.map h l hv).has

theorem DegreeBound.map {C : ℝ} (h : X.DegreeBound C) (l : F.DLink X X')
    (hs : F.G.Scales k) (hd : F.Degree k 0) :
    X'.DegreeBound C := fun B w => by
  rw [Map.link_mass hd (l.slot B w), l.rho_of_scales hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h B w) hs.nonneg

variable [A.Tensor] [A'.Tensor] {V : PlaceEnv A pr} {V' : PlaceEnv A' pr}

theorem Pre.map (h : X.Pre V) (l : F.DLink X X') (hp : F.RFProps V V' k) :
    X'.Pre V' where
  toRLaw := h.toRLaw.map l
  tape_ok := h.tape_ok.map l.tapeRad hp.scales (fun w =>
    hp.neutral (l.tape w) (h.tape_neutral w))
  slot_rank B w := by
    have he : (X'.slot B w).rank = k * (X.slot B w).rank :=
      (l.slot B w).fiber.vol_of_scales hp.scales
    rw [he, l.rho_of_scales hp.scales, h.slot_rank, mul_assoc]
  sharp B p _ _ hab := (h.sharp B p hab).map (l.rel_srad B p hab) (hp.place p) hp.degree
  lower B p _ _ hab := (l.rel_srad B p hab).red_zero (hp.place p) (h.lower B p hab)
  degree_bound := h.degree_bound.imp fun _ hc => hc.map l hp.scales hp.degree
  period p _ _ hs _ hh t :=
    (l.rel_jointRed (hp.place p) t _ _).bijective (h.period p hs hh t)
  crossing p _ _ _ he := (h.crossing p he).mono (fun _ hw => hw.map l (hp.place p))

theorem Full.map (h : X.Full V) (l : F.DLink X X') (hp : F.RFProps V V' k) :
    X'.Full V' where
  toPre := h.toPre.map l hp
  fullness B := by
    rw [funext (l.evalLoss_degree hp.degree B)]
    simpa using (h.fullness B).const_mul k

end BDiag

/-! ## Reflection -/

namespace AC.Map.DLink

theorem reflect_path_eq [F.C.Faithful] {I : Type} {E : I → I → Type}
    {Y : BDiag A E} {Y' : BDiag A' E}
    (l : F.DLink Y Y') {i j} {p q : BDiag.Path E i j}
    (h : Y'.path p = Y'.path q) : Y.path p = Y.path q :=
  Bundle.Hom.ext (((l.rel_path p).obj.eq_iff (l.rel_path q).obj).mp
    (congrArg Bundle.Hom.obj h))

end AC.Map.DLink

private theorem div_tendsto {f f' : ℝ → ℝ} {b : ℝ} (hk : k ≠ 0)
    (h : ∀ s, f' s = k * f s) (h' : Tendsto f' atTop (𝓝 (k * b))) :
    Tendsto f atTop (𝓝 b) := by
  rw [funext h] at h'
  simpa [hk] using h'.const_mul k⁻¹

namespace AC.Bundle.Hom

theorem Sharp.reflect [F.G.Faithful]
    {B D : A.Bundle} {B' D' : A'.Bundle}
    {l : F.Link B B'} {m : F.Link D D'} {f : B ⟶ᵦ D} {f' : B' ⟶ᵦ D'}
    (hf : f'.Sharp v') (h : l.relHom m f f')
    (hv : F.BarePlaceLink v v') (hd : F.Degree k t) (hk : k ≠ 0) :
    f.Sharp v := by
  have hb : Bijective f.fiber := ⟨h.fiber.reflect_injective hf.bijective.1,
    h.fiber.reflect_surjective hf.bijective.2⟩
  refine ⟨hb, div_tendsto hk (h.drop_degree hv hd) ?_⟩
  rw [← mass_diff l m hb hd]
  exact hf.tendsto

end AC.Bundle.Hom

namespace BDiag

theorem RadLaw.reflect [F.C.Faithful] (h : T'.RadLaw) (l : F.DLink T T') :
    T.RadLaw := .of_paths (fun _ _ e => l.reflect_path_eq (e h))

theorem RLaw.reflect [F.C.Faithful] (h : X'.RLaw) (l : F.DLink X X') :
    X.RLaw := .of_paths (fun _ _ e => l.reflect_path_eq (e h))

theorem IsTape.reflect [F.C.Faithful]
    (h : T'.IsTape) (l : F.DLink T T') (hs : F.G.Scales k) (hk : k ≠ 0)
    (hn : ∀ a, (T.obj a).Neutral) : T.IsTape where
  toRadLaw := h.toRadLaw.reflect l
  neutral := hn
  rank a := by
    have he (b) : (T'.obj b).rank = k * (T.obj b).rank := (l.app b).fiber.vol_of_scales hs
    apply mul_left_cancel₀ hk
    rw [← he, ← mul_assoc, ← he, h.rank a]
  split hne _ _ _ ha hb he :=
    ⟨(l.rel_rad_desc _ _ _ _).reflect_injective (h.split hne ha hb he).1,
     (l.rel_rad_desc _ _ _ _).reflect_surjective (h.split hne ha hb he).2⟩

theorem CanCross.reflect [F.C.Faithful] {s w : ℝ} {B C : Box}
    (h : X'.CanCross v' s B C w) (l : F.DLink X X') (hv : F.BarePlaceLink v v') :
    X.CanCross v s B C w :=
  (((l.rel_eval B w).redArrow hv s).ker.le_iff ((l.rel_eval C w).redArrow hv s).ker).mp h

theorem DegreeBound.reflect {C : ℝ} (h : X'.DegreeBound C) (l : F.DLink X X')
    (hs : F.G.Scales k) (hd : F.Degree k 0) (hk : 0 < k) :
    X.DegreeBound C := fun B w => by
  apply le_of_mul_le_mul_left _ hk
  rw [← Map.link_mass hd (l.slot B w), ← mul_assoc, ← l.rho_of_scales hs]
  exact h B w

variable [A.Tensor] [A'.Tensor] {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} [F.C.Faithful]

theorem Pre.reflect_aux (h : X'.Pre V') (l : F.DLink X X') (hs : F.G.Scales k)
    (hd : F.Degree k 0) (hp : ∀ p, F.BarePlaceLink (V.place p) (V'.place p)) (hk : 0 < k)
    (hn : ∀ w, (X.tape w).Neutral) :
    X.Pre V := by
  have : F.G.Faithful := hs.faithful hk.ne'
  exact {
    toRLaw := h.toRLaw.reflect l
    tape_ok := h.tape_ok.reflect l.tapeRad hs hk.ne' hn
    slot_rank B w := by
      have he : (X'.slot B w).rank = k * (X.slot B w).rank :=
        (l.slot B w).fiber.vol_of_scales hs
      apply mul_left_cancel₀ hk.ne'
      rw [← he, ← mul_assoc, ← l.rho_of_scales hs, h.slot_rank]
    sharp B p _ _ hab := (h.sharp B p hab).reflect (l.rel_srad B p hab) (hp p) hd hk.ne'
    lower B p a b hab := by
      let s := B.depthLo p (b - a)
      exact (((l.rel_srad B p hab).redArrow (hp p) s).eq_iff
        (((l.slot B _).red (hp p) s).rel_zero _)).mp (h.lower B p hab)
    degree_bound := h.degree_bound.imp fun _ hc => hc.reflect l hs hd hk
    period p _ _ he _ hh t :=
      ⟨(l.rel_jointRed (hp p) t _ _).reflect_injective (h.period p he hh t).1,
       (l.rel_jointRed (hp p) t _ _).reflect_surjective (h.period p he hh t).2⟩
    crossing p _ _ _ he := (h.crossing p he).mono (fun _ hw => hw.reflect l (hp p))
  }

theorem Full.reflect_aux (h : X'.Full V') (l : F.DLink X X') (hs : F.G.Scales k)
    (hd : F.Degree k 0) (hp : ∀ p, F.BarePlaceLink (V.place p) (V'.place p)) (hk : 0 < k)
    (hn : ∀ w, (X.tape w).Neutral) :
    X.Full V where
  toPre := h.toPre.reflect_aux l hs hd hp hk hn
  fullness B := div_tendsto hk.ne' (l.evalLoss_degree hd B) (by simpa using h.fullness B)

end BDiag
end OAI.NumberTheory.BSD
