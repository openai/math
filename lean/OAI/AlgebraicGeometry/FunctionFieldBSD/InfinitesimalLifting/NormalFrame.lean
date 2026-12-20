module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Normal
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.CoordFlat
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Eps

/-! # Local calculation of the obstruction bundle -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme Hom

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Emb

open Bundle

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] {s : Step B A k} (d : Emb s)
variable {R : Type} [CommRing R] [IsLocalRing R] {ι : Type}

lemma aug_surj [IsArtinianRing B] (x : d.Z.X.pt R) : Function.Surjective (d.aug.app x) := by
  let y := d.j.pt x
  obtain ⟨ι, _, t, h⟩ : ∃ (ι : Type) (_ : Finite ι) (t : ι → d.Y.X.Os y.support),
      d.Equation y.support t := d.equation (d.red.hom x.support)
  have v : d.j.ker.eval y = ⊥ :=
    (IdealSheafData.eval_ker_eq_bot_iff ..).mpr ⟨x,rfl⟩
  rw [IdealSheafData.eval_eq, ← le_bot_iff, Ideal.map_le_iff_le_comap] at v
  obtain ⟨w,we⟩ := s.functional (aloc d.Y.π y.support) _ _ h.cut (d.eps_mem _)
    (coordFlat h.coord) y.evalOs (le_trans
      ((sup_le_sup le_rfl (le_sup_left.trans h.cut.ge)).trans (d.j_stalk x.support).ge) v)
  intro (r : R)
  refine ⟨show d.E.fiber x from r • w, ?_⟩
  exact (congrArg (r * ·) we).trans (mul_one _)

section

variable (x : d.Z.X.pt R) (t : ι → d.Y.X.Raw)

abbrev EqAt : Prop :=
  d.Equation (d.j.pt x).support (fun n => t n (d.j.pt x).support)

def coord (h : d.EqAt x t) : d.E.fiber x →ₗ[R] (ι → R) :=
  LinearMap.pi (fun n => D.raw (t n) (h.mem n))

lemma coord_ext (h : d.EqAt x t) (u v : d.E.fiber x)
    (a : d.coord x t h u = d.coord x t h v) (b : d.aug.app x u = d.aug.app x v) :
    u = v := by
  have gen := h.cut.symm
  rw [← Ideal.span_union] at gen
  refine ideal_lin_ext gen ?_
  rintro ⟨r,hr⟩ mem
  rcases mem with ⟨n,rfl⟩ | e
  · exact congrFun a n
  · obtain rfl : r = _ := e
    exact b

lemma coord_surj (h : d.EqAt x t) (r : ι → R) :
    ∃ m, d.coord x t h (d.Jacob.app x m) = r :=
  h.coord.surjective_tangentEval r

def coordN (h : d.EqAt x t) : d.N.fiber x →ₗ[R] (ι → R) :=
  (d.coord x t h).comp (d.aug.incl.app x)

lemma coordN_bij (h : d.EqAt x t) : Bijective (d.coordN x t h) := by
  constructor
  · intro u v e
    exact Subtype.ext (d.coord_ext x t h u.val v.val e
      ((LinearMap.mem_ker.mp u.property).trans (LinearMap.mem_ker.mp v.property).symm))
  · intro r
    obtain ⟨m,e⟩ := d.coord_surj x t h r
    exact ⟨d.normal.app x m, e⟩

def coordE (h : d.EqAt x t) : d.E.fiber x →ₗ[R] (Option ι → R) :=
  LinearMap.pi (fun o => o.elim (d.aug.app x)
    (fun n => (LinearMap.proj n).comp (d.coord x t h)))

lemma coordE_bij [IsArtinianRing B] (h : d.EqAt x t) :
    Bijective (d.coordE x t h) := by
  constructor
  · intro u v e
    exact d.coord_ext x t h u v (funext fun n => congrFun e (some n)) (congrFun e none)
  · intro r
    obtain ⟨w,ew⟩ := d.aug_surj x (r none)
    obtain ⟨m,em⟩ := (d.coordN_bij x t h).2 ((fun n => r (some n)) - d.coord x t h w)
    refine ⟨m.val + w, ?_⟩
    funext o
    cases o with
    | none =>
      change d.aug.app x (m.val + w) = r none
      rw [map_add, LinearMap.mem_ker.mp m.property, zero_add, ew]
    | some n =>
      change d.coord x t h (m.val + w) n = _
      rw [map_add]
      exact congrFun (eq_sub_iff_add_eq.mp em) n

lemma coord_nat {S : Type} [CommRing S] [IsLocalRing S] (y : d.Z.X.pt S)
    (φ : R →+* S) (e : x.map φ = y) (u : d.E.fiber x)
    (hx : d.EqAt x t) (hy : d.EqAt y t) (n : ι)
    (hr : d.Y.X.RegAt (d.j.pt x).support (t n)) :
    d.coord y t hy (d.E.map φ e u) n = φ (d.coord x t hx u n) :=
  D.raw_map φ (by rw [← pt.pt_map, e]) u _ hr (hx.mem n) (hy.mem n)

end

variable [IsArtinianRing B]

lemma chart (z : d.Z.X) : ∃ (U : d.Z.X.Opens), z ∈ U ∧
    ∃ (ι : Type) (_ : Finite ι) (t : ι → d.Y.X.Raw),
      ∀ x ∈ U, d.Equation (d.j x) (fun n => t n (d.j x)) ∧
        ∀ n, d.Y.X.RegAt (d.j x) (t n) := by
  obtain ⟨ι, hι, a, h⟩ :
      ∃ (ι : Type) (_ : Finite ι) (a : ι → d.Y.X.Os (d.j z)), d.Equation (d.j z) a :=
    d.equation (d.red.hom z)
  choose t hr e using fun n => d.Y.X.exists_regAt (a n)
  rw [← funext e] at h
  obtain ⟨U, hu, op, hz⟩ := mem_nhds_iff.mp ((d.j.continuous.tendsto z).eventually
    ((h.eventually t hr).and (Filter.eventually_all.mpr (fun n => (hr n).eventually))))
  exact ⟨⟨U,op⟩, hz, ι, hι, t, fun _ hx => hu hx⟩

lemma normal_surj (x : d.Z.X.pt R) : Function.Surjective (d.normal.app x) := by
  obtain ⟨U, hx, ι, hι, t, h⟩ := d.chart x.support
  have a : d.EqAt x t := (h _ hx).1
  intro w
  obtain ⟨m, e⟩ := d.coord_surj x t a (d.coordN x t a w)
  exact ⟨m, (d.coordN_bij x t a).1 e⟩

instance : Framed d.N where
  frames z := by
    obtain ⟨U, hz, ι, hι, t, h⟩ := d.chart z
    exact ⟨U, hz, ι, hι, ⟨{
      coord x hx := d.coordN x t (h _ hx).1
      bij x _ := d.coordN_bij x t _
      natural hx hy φ e m n :=
        d.coord_nat _ t _ φ e m.val (h _ hx).1 (h _ hy).1 n ((h _ hx).2 n)
    }⟩⟩

instance : Framed d.E where
  frames z := by
    obtain ⟨U, hz, ι, hι, t, h⟩ := d.chart z
    exact ⟨U, hz, Option ι, inferInstance, ⟨{
      coord x hx := d.coordE x t (h _ hx).1
      bij x _ := d.coordE_bij x t _
      natural hx hy φ e m o := by
        cases o with
        | none => exact d.aug.natural φ e m
        | some n => exact d.coord_nat _ t _ φ e m (h _ hx).1 (h _ hy).1 n ((h _ hx).2 n)
    }⟩⟩

end Emb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
