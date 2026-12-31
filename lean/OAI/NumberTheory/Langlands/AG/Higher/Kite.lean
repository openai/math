module

public import OAI.NumberTheory.Langlands.AG.Higher.Forge
import OAI.NumberTheory.Langlands.AG.Higher.Cast
import OAI.NumberTheory.Langlands.AG.Space.External

/-!
# Homotopy invariance for trivial affine bundles

Injectivity by pulling finite chains back to generic sections. For
surjectivity, take a normalized chain and compare two pulls: identity,
and generic constant in the affine factor. Use a complex of singular
simplices into the space of substitutions (coordinatewise affine
self-map and new simplex parameter) satisfying the admissibility
condition for pulls. Facets and boundaries give zero in the output
modulo boundaries, so the banner comparison lemma applies.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space


namespace Kite
open _root_.Topology Filter simplex
open scoped RatTopology

variable {k : Type} [Field k] {ι : Type} {X : Space k} {n m t : ℕ} {i : ℤ}
local notation "E" => plane k ι
local notation "Y" => X ×ₛ E
local notation "N" => Nat.card ι
local notation "π" => (prod.fst : (Y) ⟶ X)

variable (X) in
def inc (a : (E).BasePts) : X ⟶ Y :=
  prod.lift (𝟙 X) (baseConst X a)

/- Parameters of affine self-maps (per-coordinate dilation and translation). -/
local notation "H" => E ×ₛ E

variable (X) in
def morph : (Y) ×ₛ (H) ⟶ Y where
  app x := (x.1.1, fun i => x.2.1 i * x.1.2 i + x.2.2 i)
  naturality f x := Prod.ext rfl (funext fun i => by
    change f _ * f _ + f _ = f (_ * _ + _)
    rw [map_add,map_mul])

variable (X) in
def scan (n : ℕ) : (Y) ×ₛ pad (H) n ⟶ pad (Y) n :=
  prod.lift (prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ morph X) (prod.snd ≫ prod.snd)

variable (X) in
def aimMap (x : Sig (pad (H) n) m) : pad (Y) m ⟶ pad (Y) n :=
  post _ x ≫ scan X n

def dial (n : ℕ) (a : (H).BasePts) : Sig (pad (H) n) n :=
  prod.lift (baseConst _ a) (𝟙 _)

def start : (H).BasePts := (fun _ => 1,fun _ => 0)

def stop (a : (E).BasePts) : (H).BasePts := (fun _ => 0,a)

lemma aim_start : aimMap (ι:=ι) X (dial n start) = 𝟙 _ := by
  refine Space.hom_ext fun A _ => Prod.ext (Prod.ext rfl (funext fun _ => ?_)) rfl
  change algebraMap k A 1 * _ + algebraMap k A 0 = _
  rw [map_one,map_zero,one_mul,add_zero]; rfl

lemma aim_stop (a : (E).BasePts) :
    aimMap X (dial n (stop a)) = along (π ≫ inc X a) n := by
  refine Space.hom_ext fun A _ => Prod.ext (Prod.ext rfl (funext fun _ => ?_)) rfl
  change algebraMap k A 0 * _ + _ = _
  rw [map_zero,zero_mul,zero_add]; rfl

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] [Finite ι]

omit [Good X] in
lemma smooth : BSmooth π N := (plane_board k ι).fst

omit [Good X] in
lemma pole (i : ℤ) : Leg π (i+N-i) := by simpa using leg (smooth (X:=X) (ι:=ι))

lemma sections {s : Set (pad (Y) n).BasePts}
    (c : IsConstructible s) (h : Weft (i+N) s) :
    ∀ᶠ a in wide Set.univ, Weft i ((along (inc X a) n).app ⁻¹' s) := by
  induction n with
  | zero =>
    refine Eventually.of_forall fun _ m e _ => (Thin.empty _).sub (fun x _ => ?_)
    cases m with
    | zero => exact isEmptyElim x.2
    | succ => exact Fin.elim0 (e 0)
  | succ n ih =>
    refine ((eventually_all.mpr fun j : Fin (n+1) =>
      ih (c_pre _ c) (h.pre j.succAbove)).and
      (wide_fiber (shelf _ _ ≫ prod.snd) c (h.thin.mono
        (show _ ≤ i+n+N by omega)) (plane_body k ι).eq.ge)).mono ?_
    rintro a ⟨f,g⟩
    refine Weft.facets ((g.image (along π _)).sub (fun x hx => ⟨_,⟨hx,?_⟩,rfl⟩)) f
    change (baseConst X a).app x.1 = a
    simp

lemma descend {z} (h : z ∈ chain (Y) (i+N) n) :
    ∃ a, Aim i (i+N) i π (𝟙 X) (along (inc X a) n) z := by
  have := wide_plane k ι
  obtain ⟨a,t⟩ := (sections (c_shadow z) (shadow_weft h)).exists
  exact ⟨a,pole i,leg_id X i,rfl,h,t⟩

lemma scan_thin {s : Set (pad (Y) n).BasePts} (c : IsConstructible s) (h : Thin s i) :
    Thin ((scan X n).app ⁻¹' s) (i+(N+N)) := by
  let g := prod.lift (scan (ι:=ι) X n)
    (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ prod.fst ≫ prod.fst))
  have hg : Function.Injective (g.app (A:=CommAlgCat.of k k)) := by
    rintro ⟨⟨x,b⟩,⟨u,v⟩,t⟩ ⟨⟨x',b'⟩,⟨u',v'⟩,t'⟩ e
    obtain rfl : x=x' := congrArg (fun y => y.1.1.1) e
    obtain rfl : t=t' := congrArg (fun y => y.1.2) e
    obtain rfl : b=b' := congrArg (fun y => y.2.1) e
    obtain rfl : u=u' := congrArg (fun y => y.2.2) e
    obtain rfl : v=v' := funext fun j => add_left_cancel (a:=u j * b j)
      (congrArg (fun y => y.1.1.2 j) e)
    rfl
  rw [Thin,← wt_inj g (c_pre _ c) hg.injOn]
  have t : Thin (Set.univ : Set (E).BasePts) N := (plane_body k ι).eq.le
  exact (h.cross (t.cross t)).sub (by rintro _ ⟨x,hx,rfl⟩; exact ⟨hx,trivial,trivial⟩)

open Run
variable {z : block (X ×ₛ plane k ι) n}

def stack (i : ℤ) (z : block (Y) n) :=
  warp i ((scan X n).app ⁻¹' shadow z)

def house (i : ℤ) (z : block (Y) n) :=
  roof (stack i z) prod.snd

lemma royal (h : z ∈ chain (Y) i n) : Royal (house i z) := by
  unfold house
  refine roof_royal fun m a ha => ?_
  have l : Light (stack i z) (rush (H) a) ((ι ⊕ ι) ⊕ Fin m) := by
    apply warp_light _ _ (c_pre _ (c_pre _ (c_shadow z)))
    exact (scan_thin (c_pre _ (c_shadow z)) (shadow_weft h a ha)).mono (by
      rw [Nat.card_sum,Nat.card_sum,Nat.card_fin]; omega)
  obtain ⟨b,hb⟩ := ha.hasLeftInverse
  let u := (plane.split (k:=k) (ι:=ι) (κ:=ι)).symm
  let v := simplex.chart k m
  have := prod.map_iso u.hom v.hom
  refine (l.roof ((inside_arrow a).comp prod.snd)).solid
    (asIso (prod.map u.hom v.hom) ≪≫ plane.split.symm)
    (rush (H) b) (fun _ x hx => ?_)
  exact prod.hom_ext rfl (hx.2.retract hb)

omit [Good X] in
lemma aim (h : z ∈ chain (Y) (i+N) n) {s x}
    (hx : x ∈ house (i+N) z s m) :
    Aim i (i+N) (i+N) π π (aimMap X x) z :=
  ⟨pole i,pole i,rfl,h,hx.1⟩

section
variable {z : block (X ×ₛ plane k ι) (t+1)}

lemma flag (a : (H).BasePts) (h : Weft i ((aimMap X (dial (t+1) a)).app ⁻¹' shadow z)) :
    Flag (house i z) (dial (t+1) a) :=
  roof_flag rfl (fun _ b => h.pre b)

def label (z : block (Y) (t+1)) (x : Sig (pad (H) (t+1)) (t+1)) :=
  castAt π (aimMap X x) z

lemma tint (h : z ∈ chain (Y) (i+N) (t+1)) (hz : Moore z) :
    Tint (house (i+N) z) ((script (Y) (i+N)).b t) (label z) where
  facet s j hj x hx := by
    obtain ⟨g,e⟩ := hx.2.facet hj
    let u := prod.lift (aimMap X x ≫ prod.fst) (prod.snd ≫ g)
    have p : u ≫ rush (Y) j.succAbove = aimMap X x :=
      prod.hom_ext rfl (congrArg (prod.snd ≫ ·) e)
    have o : page _ j.succAbove z = 0 := hz j
    rw [label,← (aim h hx).via _ p,o,map_zero]
    exact Submodule.zero_mem _
  boundary _ hx := (aim h hx).alt

lemma slide (h : z ∈ chain (Y) (i+N) (t+1)) (hz : Moore z) :
    ∃ w ∈ (script X i).z t, z - back π _ w ∈ (script (Y) (i+N)).b t := by
  have h' : z ∈ (script (Y) (i+N)).z t := Tape.mem_z.mpr ⟨h,by
    rw [script_d,edge_alt]
    have e : ∀ j : Fin (t+1), page _ j.succAbove z = 0 := hz
    simp [alt,e]⟩
  obtain ⟨a,ha⟩ := descend h
  refine ⟨_,ha.along_z h',?_⟩
  have u := (tint h hz).match_flags (royal h)
    (flag start (by rw [aim_start]; exact shadow_weft h))
    (flag (stop a) (by rw [aim_stop]; exact (ha.smooth smooth rfl).clean))
  rw [label,aim_start,cast_id (pole i),label,aim_stop] at u
  rw [ha.smooth_cast smooth]
  exact u

end

lemma fly : Wind π N := by
  intro i t
  refine ⟨back_map smooth rfl, ?_, ?_⟩
  · intro z hz hb
    obtain ⟨w,hw,e⟩ := Tape.mem_b.mp hb
    change edge _ w = back π _ z at e
    obtain ⟨a,ha⟩ := descend hw
    refine Tape.mem_b.mpr ⟨_,ha.chain,?_⟩
    have x := aim_id (leg_id X i) (Tape.mem_z.mp hz).1
    rw [script_d,ha.along_edge,e,back_cast_eq (leg_id X i) smooth,
      x.split (pole i) rfl rfl,cast_id (leg_id X i)]
  · intro z hz
    obtain ⟨w,hw,b,m⟩ := moore_clean hz
    obtain ⟨v,hv,q⟩ := slide hw m
    exact ⟨v,hv,by simpa using ((script _ _).b _).add_mem b q⟩

end Kite

open scoped RatTopology
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]

public theorem Breeze.proved : Breeze k where
  plane_wind _ _ _ _ := Kite.fly
