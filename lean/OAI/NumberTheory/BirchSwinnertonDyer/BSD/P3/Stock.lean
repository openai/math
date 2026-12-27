module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Role
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Dive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q.PairHalo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Density

/-!
Bridge the current and the measured boxes. A dive at the level of
slot-sheaves (one beam entering another) gives an image inclusion in the
cinema. Here we read this for the two directions of trapping a factor,
and prepare label conversion for the actual density inequalities.
-/

@[expose] public noncomputable section

/-! ## Diving into matrix boxes -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement.Drama
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Current
open scoped Cut

attribute [local irreducible] QSlot

section
variable {I T C : Type*} [Finite I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {X : Sh I T C} {ps : List (Cut T)}
  {x y z : Folio T} {a b : TowerEnd X ps} {d e : Cut T}
  (l : QSlot.Live X ps z.ps)

private lemma cofactor
    (h : Enters (Current.beam l d a) (Current.beam l e b))
    (hx : x ≤ z) (hy : y ≤ z) (xp : x.ps = z.ps) (yp : y.ps = z.ps)
    (xt : x.d = z.d - d.val) (yt : y.d = z.d - e.val) :
    ∃ f, Folio.restrict _ hx ≫ TowerEnd.gamma _ l z.d a =
      f ≫ Folio.restrict _ hy ≫ TowerEnd.gamma _ l z.d b := by
  obtain ⟨_,_⟩ := x
  obtain ⟨_,_⟩ := y
  obtain ⟨qs,t⟩ := z
  dsimp only at xp yp xt yt
  subst_vars
  obtain ⟨g,hg⟩ := h
  have step : (t - d.val) + (d.val - e.val) ≤ t - e.val := le_of_eq (by abel)
  refine ⟨(sections ..).map (g.app _ _ step), ?_⟩
  rw [Folio.restrict, Folio.restrict, Folio.Sends.res_of_deg, Folio.Sends.res_of_deg]
  have eq : (Current.beam l d a).app _ _ (sub_add_cancel t d.val).le =
      g.app _ _ step ≫ (Current.beam l e b).app _ _ (sub_add_cancel t e.val).le := by
    rw [← hg, Sat.relax_app, Sat.comp_app _ _ step (sub_add_cancel ..).le]
  rw [beam_post, beam_post] at eq
  have sec := congrArg (sections I C).map eq
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at sec
  exact sec

end

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
  {I : Type} [Fintype I] [LinearOrder I]
  (A : Drama R z c p n) (B : Block z I) {x y t : State p I}
  {ps : List (Cut (Absolute.T I p))} {a b : TowerEnd (A.mat B) ps} {d e : Cut (Absolute.T I p)}
  (l : QSlot.Live (A.mat B) ps t.box.pins)

def audition : TowerEnd (A.mat B) ps →+* End (A.obj B t) :=
  (A.ush B t).comp (TowerEnd.gamma _ l _)

lemma image_le_of_enters (h : Enters (Current.beam l d a) (Current.beam l e b))
    (hx : x ≤ t) (hy : y ≤ t)
    (xp : x.box = t.box) (yp : y.box = t.box)
    (xt : x.tw = t.tw - d.val) (yt : y.tw = t.tw - e.val) :
    imageSubobject (A.arr B hx ≫ A.audition B l a) ≤
      imageSubobject (A.arr B hy ≫ A.audition B l b) := by
  obtain ⟨f,eq⟩ := cofactor (z:=t.folio) l h (State.folio_mono hx) (State.folio_mono hy)
    (congrArg (fun r => r.pins) xp) (congrArg (fun r => r.pins) yp) xt yt
  have eq' := congrArg (A.through B (s:=x) (t:=t)) eq
  rw [A.through_comp B (t:=t), A.through_comp B (t:=y), A.through_comp B (t:=t),
    through_res A B hx, through_res A B hy] at eq'
  exact (congrArg (fun g => imageSubobject g) eq').trans_le (imageSubobject_comp_le ..)

end BSD.P3.Timepiece.Escapement.Drama

/-! ## Chart conversion -/

namespace BSD.P3.Timepiece.Escapement.Atom
open Cyc WeilGroup Q Common.Hodge P2 _root_.MeasureTheory MeasureTheory Filter Set

variable {p : Nat.Primes} (b : Atom p) (r q : WeilGroup p)

/-- Label in the default reading corresponding to label w in (r,q). -/
abbrev label := carry (r / q) (gal q)

lemma label_apply (w) : label r q w = r*w/q := by
  rw [carry_apply]
  refine WeilGroup.ext ?_ ?_
  · simp [conjugate_gal, div_eq_mul_inv, mul_assoc]
  · simp
    abel

lemma label_strength (E : Seam) (φ ψ) (w) :
    strength ⟨0,r⟩ ⟨0,q⟩ E φ ψ w = (p : ℝ)^r.deg * E.density (φ,ψ) (label r q w) := by
  have e (r : WeilGroup p) : Fob.mk 0 r = (Fob.base p).shift r := Fob.ext rfl (one_mul r).symm
  rw [e, e q, strength_shift, strength, Fob.rep_base, Fob.rep_base, TimeType.R, Phase.rep_t, label_apply]
  rfl

/-! Atom written for default readings. -/

def book := translate (gal q) b.A
def point := label r q b.σ.val
def key := q.deg - b.a
def fee := weight (b.book q) (b.point r q) (b.key q) 1

lemma y_label : q.hatTilt b.y = root (b.key q) (b.book q).t := by
  rw [y, book, translate_t, hatTilt_apply, ← RingAut.mul_apply, ← zpow_add, root, key]
  rw [phi_smul, show -q.deg + b.a = -(q.deg - b.a) by omega]

lemma x_label : r.hatTilt b.x = (b.point r q).hatTilt (root (b.key q) (b.book q).t) := by
  rw [← b.y_label, ← RingAut.mul_apply, ← hatTilt_mul, point, label_apply, div_mul_cancel,
    hatTilt_mul, RingAut.mul_apply, x, hatTilt_inertia _ (inert.deg_val _)]

lemma fee_eq : (p : ℝ)^r.deg * b.fee r q = b.mass := by
  rw [fee, Q.weight, point, label_apply, Chart.beta, book, translate_wt, key, mass]
  simp [scale]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  rw [mul_comm, mul_assoc, ← zpow_add₀ hp, sub_add_cancel, mul_assoc, ← zpow_add₀ hp, sub_add_cancel]

lemma fee_pos : 0 < b.fee r q := by
  have pos := b.mass_pos
  rw [← fee_eq b r q] at pos
  exact pos_of_mul_pos_right pos (zpow_nonneg (by positivity) _)

/-- An enclosing halo and exact density transport on late flakes. -/
lemma Melting.halo {m} (h : b.Melting m) (K : ℝ) :
    ∀ᶠ n in atTop, ∃ W, ∃ hW : Halo (b.book q) (b.point r q) K W,
      ∀ c : ℝ, 0 ≤ c → ∀ w,
        (p : ℝ)^r.deg * hW.profile (c * b.fee r q) (label r q w) = c * outProf (m n) w := by
  obtain ⟨V,hi,v⟩ := exists_halo (b.book q) (b.point r q) K
  have inc : ∀ g ∈ b.A.H, b.σ.val*g ∈ label r q ⁻¹' V := by
    intro g hg
    rw [mem_preimage, carry_mul]
    exact (v.stable _ ((translate_H ..).mpr hg) _).mpr hi
  filter_upwards [h _ (v.clopen.isOpen.preimage (label r q).continuous) inc] with n hn
  obtain ⟨U,sub,u⟩ := hn
  have sub' : label r q '' U ⊆ V := image_subset_iff.mpr sub
  have w : Halo (b.book q) (b.point r q) K (label r q '' U) := by
    -- As in PairHalo
    refine ⟨?_, u.ne.image _, ?_, fun _ h => v.deg _ (sub' h), fun _ h => v.near _ (sub' h)⟩
    · rw [Homeomorph.image_eq_preimage_symm]
      exact u.clopen.preimage (label r q).symm.continuous
    intro g hg k
    obtain ⟨g,rfl⟩ := (conjugate (gal q)).surjective g
    obtain ⟨k,rfl⟩ := (label r q).surjective k
    dsimp only
    rw [← carry_mul, carry_mem, carry_mem]
    exact propext (u.stable _ ((translate_H ..).mp hg) _)
  refine ⟨_,w,fun c hc k => ?_⟩
  rw [u.shape]
  by_cases h : k ∈ U
  · rw [w.inside (mul_nonneg hc (b.fee_pos r q).le) ((carry_mem ..).mpr h),
      measure_carry, indicator_of_mem h, ← b.fee_eq r q]
    ring
  · rw [w.outside (mt (carry_mem ..).mp h), indicator_of_notMem h, mul_zero, mul_zero]

end BSD.P3.Timepiece.Escapement.Atom

/-! ## Reading the factor -/

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge _root_.MeasureTheory MeasureTheory

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {s t : State p I} {i j : I}

attribute [local irreducible] QSlot
open Current

variable (ne : i ≠ j) (r q : WeilGroup p) (hx : s.Live i) (hy : s.Live j) (b : Atom p)
local notation "L" => M.pairLayer 1 B ne
local notation "A" => M.drama 1

omit [LinearOrder I] in
include hx hy in
lemma pair_live : QSlot.Live ((M.fplus 1).mat B) (pins p i j) s.box.pins := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hj
  · exact M.ψ_live 1 B hx _ List.mem_cons_self
  · exact M.ψ_live 1 B hy _ hj

abbrev pairLens : Ops ((M.fplus 1).mat B) i j →+* End ((A).obj B s) :=
  (A).audition B (M.pair_live B hx hy)

local notation "read" => M.pairLens B hx hy

lemma read_x (z) :
    read ((L).scalar .fst (r.hat (AInf.teich z))) = M.ψ B r hx z := by
  rw [← ψW_teich]
  rfl

lemma read_y (z) :
    read ((L).scalar .snd (q.hat (AInf.teich z))) = M.ψ B q hy z := by
  rw [← ψW_teich]
  rfl

open Timepiece.Q Cyc

def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Atom.page := atom (b.book q) (amb p) (b.point r q) (b.key q) 1

lemma read_atom :
    read ((L).bi (b.page r q)) = M.flake B r q hx hy b := by
  rw [Atom.page, atom, pow_one (_ : Bi p), Chart.factor, map_sub, Layer.bi_y, Layer.bi_x,
    show (b.book q).input false (b.key q) = root _ (b.book q).t from rfl,
    ← b.x_label, ← b.y_label, map_sub, ← q.hat_teich, ← r.hat_teich,
    read_x, read_y, flake]

lemma read_congr {x y} (h : TowerEnd.slot _ (M.pair_live B hx hy) x =
    TowerEnd.slot _ (M.pair_live B hx hy) y) : read x = read y :=
  congrArg (fun u => (A).ush B s ((Γmap (End.coeHom u)).app s.tw)) h

lemma read_side (w : Side) {U} (m : MeasurableSet U)
    (h : (s.rim (w.axis i j)).depth.Supported U) :
    read ((L).proj (w.proj ⁻¹' U)) = 1 := by
  rw [← map_one read, Layer.proj_side _ w m]
  apply M.read_congr B hx hy
  rw [map_one (TowerEnd.slot _ (M.pair_live B hx hy))]
  refine ((L).A.event_slot_one _ m (d:=s.box.d _) h _
    ((M.pair_live B hx hy).subset w.sub) (QSlot.killed _ (s.box.pin_mem ?_)))
  cases w
  · exact hx
  · exact hy

lemma read_sector {U V} (m : MeasurableSet U) (n : MeasurableSet V)
    (u : (s.rim i).depth.Supported U) (v : (s.rim j).depth.Supported V) :
    read ((L).proj (U ×ˢ V)) = 1 := by
  change read ((L).proj (Side.fst.proj ⁻¹' U ∩ Side.snd.proj ⁻¹' V)) = _
  rw [Events.inter _ (m.preimage Side.fst.measurable) (n.preimage Side.snd.measurable),
    map_mul, M.read_side B ne hx hy .fst m u, M.read_side B ne hx hy .snd n v, mul_one]

open scoped Cut
variable {U V : Set (Phase p)}
  (proj : M.pairLens B hx hy ((M.pairLayer 1 B ne).proj (U ×ˢ V)) = 1)
  {d : Cut (Absolute.T I p)} (f : t ≤ s) (box : t.box = s.box)
  (step : t.tw = s.tw - d.val)

local notation "live" => M.pair_live B hx hy

include proj box step

lemma read_upper (h :
    Enters (beam live 0 ((L).crop (U ×ˢ V) (b.page r q))) (beam live d 1)) :
    imageSubobject (M.flake B r q hx hy b).coeHom ≤ imageSubobject ((A).arr B f) := by
  have g : imageSubobject ((A).arr B (le_refl s) ≫ read ((L).crop (U ×ˢ V) (b.page r q))) ≤
      imageSubobject ((A).arr B f ≫ read 1) :=
    (A).image_le_of_enters B live h (le_refl s) f rfl box (sub_zero _).symm step
  rw [Layer.crop_eq, map_mul, read_atom, proj, mul_one, map_one read,
    Drama.arr_refl, Category.id_comp] at g
  simpa using! g

lemma read_lower (h :
    Enters (beam live d ((L).proj (U ×ˢ V))) (beam live 0 ((L).bi (b.page r q)))) :
    imageSubobject ((A).arr B f) ≤ imageSubobject (M.flake B r q hx hy b).coeHom := by
  have g : imageSubobject ((A).arr B f ≫ read ((L).proj (U ×ˢ V))) ≤
      imageSubobject ((A).arr B (le_refl s) ≫ read ((L).bi (b.page r q))) :=
    (A).image_le_of_enters B live h f (le_refl s) box rfl step (sub_zero _).symm
  rw [read_atom, proj, Drama.arr_refl, Category.id_comp] at g
  simpa using! g

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
