module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Well
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Underflow

/-!
# The finite seam laws via meromorphic compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

/-!
## Curve-stack criterion for slot-to-cap maps
-/

section

open CMP Function

variable {R : Type} [Ring R]
variable {S : Finset VPlace} {C : Curve R}
  {T : ↥S → Ob R}

def pour (M : Submodule R C.A) (ins : ∀ v, T v →ₗ[R] C.L v) :
    (∀ v, T v) →ₗ[R] C.P S M :=
  C.mkP S M ∘ₗ LinearMap.piMap ins

lemma poured
    (M : Submodule R C.A) (ins : ∀ v, T v →ₗ[R] C.L v)
    {A : Type} [AddCommGroup A] [Module R A]
    (u : A →ₗ[R] ∀ v, T v)
    {f : C.Fil} (good : f.Good) {d : Holes} (hd : Here S d) (ne : S.Nonempty)
    (eq : M = f.mer S)
    (j : f.reg d ≃ₗ[R] A)
    (knot : ∀ v : ↥S, f.tail v (d v) → T v)
    (bij : ∀ v, Bijective (knot v))
    (round : ∀ v y, ins v (knot v y) = y.val)
    (restrict : ∀ v x, knot v (f.onTails S d x v) = u (j x) v) :
    Injective u ∧ Exact u (pour M ins) ∧ (f.Hot d → Surjective (pour M ins)) := by
  let knots := fun (y : ∀ v : ↥S, f.tail v (d v)) => fun v => knot v (y v)
  have eqn y : pour M ins (knots y) = f.stack S M d y := congrArg (C.mkP S M)
    (funext fun v => round v (y v))

  have sq x : u (j x) = knots (f.onTails S d x) := (funext fun v => restrict v x).symm
  refine ⟨?_,?_,?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := j.surjective a
    obtain ⟨y,rfl⟩ := j.surjective b
    rw [sq,sq]
    exact fun e => congrArg j (good.onTails_inj ne (funext fun v => (bij v).1 (congrFun e v)))
  · intro t
    constructor
    · intro h
      choose y hy using fun v => (bij v).2 (t v)
      have ey : knots y = t := funext hy
      rw [← ey,eqn] at h
      obtain ⟨x,rfl⟩ := (f.stack_exact eq hd y).mp h
      exact ⟨_,(sq x).trans ey⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := j.surjective a
      rw [sq,eqn]
      exact (f.stack_exact eq hd _).mpr ⟨x,rfl⟩
  · intro h z
    obtain ⟨t,rfl⟩ := f.stack_surj eq hd h z
    exact ⟨_,eqn t⟩

end

/-!
## Strong stack on a read port
-/

section

open Studio Local CMP

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {F : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {N : Nominal R} {B : Album N} {T : Staff F I}

theorem strong_of_read (H : River p B T)
    (X x k A C) {d} {V : Finset VPlace} (hd : Here V d) (ne : V.Nonempty)
    {u : ↥V → Tuner} (hu : ∀ v, (u v).v = v.val) (m)
    {s : Finset ℕ} {Z : DC R} {σ : _ →ₗ[R] Z}
    (h : Harbor ((T.patch x A C).F m) k s x (B.curve (digits p m I) X.test) σ)
    (eq : (B.fil _ _).mer V = h.fil.mer V)
    (link : ∀ v : ↥V, H.ins X x k A C d v (u v) m =
      h.enter v (-drip K x d) (d v) ((u v).trig K x) (u v).gain) :
    H.Strong X x k A C d V u m := by
  let kap (v : ↥V) := Ob.of R ((feeder T x k A C d (u v) m).cycles 0)
  have l v := lined K x (hu v) d
  have o := h.read
  have hot (van : (Hold ((T.patch x A C).F m) k x d).Van 1) : h.fil.Hot d :=
    o.toFit.hot o.laws_on (o.bright o.toStamp van)
  suffices g : Function.Injective (feeds T x k A C d V u m) ∧
      Function.Exact (feeds T x k A C d V u m) (H.stack X x k A C d V u m) ∧
      (h.fil.Hot d → Function.Surjective (H.stack X x k A C d V u m)) from
    ⟨g.1,g.2.1,fun van => g.2.2 (hot van)⟩
  refine poured (T := kap) _ (fun v => H.ins X x k A C d v (u v) m) _
    o.good hd ne eq (o.cycleEquiv d).symm
    (fun v => h.knot v _ _ _ _) (fun v => h.knot_bij (l v)) ?_ ?_
  · intro v y; rw [link]; exact h.enter_knot (l v) y
  · intro v a
    obtain ⟨z,rfl⟩ := (o.cycleEquiv d).surjective a
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext (Port.knot_global o (l v) (o.cycleRead_spec z) rfl).symm

end

/-!
## Meromorphic compatibilities of paid wells
-/

section

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Spools R (Paint K)} {s : Shader p I}
  {T : Staff (S.warp p) I} {O : Coat s T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
open CMP
variable {B : Album S.nominal} {A : Affix S.F B} {g : A.Billed}
variable {X Y : Fan} {x y : ℕ} {k j : Set (Paint K)}
  {a c a' c' : ℝ} {m : ℕ}
  {h : Base X x k} {h' : Base Y y j}

namespace Well

variable (w : Well O g h a c m)

lemma paid {d e : Paint K} (p₀ : Pegs K X.face d) (q : Pegs K X.face e)
    (l : d + O.due x a c m ≤ e) (z) :
    (w.site.port.emb d).f z =
    ((A.place (digits p m I) X.test (h.cut A)).emb e).f (((tap O x a c m k).map l).f z) := by
  rw [w.emb, ← (A.place _ _ _).up (p₀.add (h.due_pegs O a c m)) q l,
    Op.post_apply]

lemma fits_down (crew : O.Crew ρ D) {n} (w' : Well O g h a c n)
    (i : n ≤ m) {d : Paint K} (peg : Pegs K X.face d) :
    w.site.port.Fits w'.site.port (A.map (digits.down p I i) _) (((T.patch x a c).slot k d).down i) := by
  intro z
  have q := peg.add (h.due_pegs O a c m)
  have l := add_le_add_right (O.due_mono crew.pos.le x a c i) d
  rw [w.emb, w'.paid peg q l, g.place_map (h.cut A) _ q]
  exact congrArg _ (tap_down x a c k crew i le_rfl l z)

lemma fits_face {h₂ : Base Y x j}
    (w' : Well O g h₂ a c m) (q : Y ≤ X) {d} (peg : Pegs K X.face d)
    (i : ((T.patch x a c).F m).Covers k j) :
    w.site.port.Fits w'.site.port (A.plain _ (Fan.test_mono q)) (i.map d) := by
  have cov : (S.F (digits p m I)).Covers k j :=
    fun e => (g.place_to _ (h.cut A) (h₂.cut A) (Fan.test_mono q) e).den
  intro z
  rw [w.emb,w'.emb, g.place_fits _ (h.cut A) (h₂.cut A) _
    (peg.add (h.due_pegs O a c m)), ← tap_restrict O x a c m cov,
    Op.restrict_map_apply]
  rfl

lemma fits_raise (crew : O.Crew ρ D) (w' : Well O g h a' c' m)
    (t : s.Step a c a' c') {d} (peg : Pegs K X.face d) :
    w.site.port.Fits w'.site.port (DC.id _)
      ((((T.raise x a c a' c').op m).cut (Set.empty_subset k)).diag d) := by
  obtain ⟨e,q,i,j⟩ := directed_mist K X.face _
    (peg.add (h.due_pegs O a' c' m)) _ (peg.add (h.due_pegs O a c m))
  intro z
  rw [w.paid peg q j,w'.paid peg q i, ← (tap_raise x m k crew t).map i j, Op.putR_map]
  rfl

end Well

end

/-!
## The finite seam laws via meromorphic compatibility
-/

section

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Spools R (Paint K)} {s : Shader p I}
  {T : Staff (S.warp p) I} {O : Coat s T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
open CMP
variable {B : Album S.nominal} {A : Affix S.F B} {g : A.Billed}

variable (W : Wells O g) (crew : O.Crew ρ D)
include crew

lemma lattice : W.river.Lattice where
  strong {X x k} h a c {_ _} hv hp {_} hu m := by
    obtain ⟨rfl,_⟩ := show Base X x k from h
    exact strong_of_read _ _ _ _ _ _ hv ⟨_,hp⟩ hu m (W.well h a c m).site
      ((W.well h a c m).change.mer hp) (fun _ => W.ins h _ _ _ _ _ _)
  injective {_ _ _} h a c d {_ _} hv m := by
    rw [W.ins h]; exact Harbor.injective _ (h.line d hv)
  range {_ _ _} h a c d {_ _} hv off m := by
    rw [W.ins h,Harbor.range _ (h.line d hv)]
    exact ((W.well h a c m).change.off off _).symm
  down {_ _ _} h a c d {_ _} hv {m n} i z := by
    rw [W.ins h,W.ins h]
    exact (relay (W.well h a c n) (W.well h a c m) (map_link g _ (digits.down p I i))).push
      (h.line d hv) (h.line d hv) (Tow.down _ i _ _ _)
      ((W.well h a c n).fits_down crew _ i (h.peg d)) z
  up {_ x _} h a c {d e} i {_ _} hv m z := by
    rw [W.ins h,W.ins h]
    let t := (W.well h a c m).site
    have j := neg_le_neg (drip_mono K x i)
    exact t.refl.push (h.line d hv) (h.line e hv) (Tow.up _ _ j)
      (fun x => (t.port.up (h.peg d) (h.peg e) j x).symm) z
  face {_ _} q {_ _ _} h h' a c d {_ _} hv m cov i z := by
    rw [W.ins h,W.ins h']
    exact (relay (W.well h' a c m) (W.well h a c m)
      (plain_link g _ _ _ (Fan.test_mono q))).push
      (h'.line d hv) (h.line d hv) (Tow.route (cov.to _) i)
      ((W.well h' a c m).fits_face _ q (h'.peg d) cov) z

theorem Wells.flows
    (cut : ∀ Z, A.cut Z = Z.cut K)
    (etch : Etch O ρ D)
    (hr : Continuous (ρ : _ → _))
    (act : ∀ m, Dye.Action (fun g => digits.mat m (ρ g))) :
    W.river.Flows O ρ D where
  toLattice := lattice W crew
  raise {_ _ _} h {a c a' c'} s d {_ _} hv m z := by
    rw [W.ins h,W.ins h]
    exact (relay (W.well h a c m) (W.well h a' c' m) (Harbor.refl _)).push
      (h.line d hv) (h.line d hv) (Tow.diag _ _ _)
      ((W.well h a c m).fits_raise crew _ s (h.peg d)) z
  move {_ _} q {_ _ _ _} h h' {_} he mem {a c a' c' _ _ _ d e} price {_ _} hv m cov i z := by
    rw [W.ins h,W.ins h']
    let u := W.well h a c m
    let v := W.well h' a' c' m
    have fits := u.fits_move v q he mem price cut etch hr (act m)
      (h'.peg e) (h.peg d) (add_sub_cancel _ _).le cov
    exact (relay v u (shift_link g _ _ (act m) (Fan.test_mono q))).push
      (h'.line e hv) (h.line d hv)
      ((Tow.op _ _ _).comp (Tow.route (cov.to _) i)) fits z

end

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
