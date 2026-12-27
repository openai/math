module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Duet.Canopy
public import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Boundary comparison

We construct the bounded sequence on the outer circles. On each
circle we use freedom to change matching bases in the analytic
prescription: replace a fixed pair s by its m-th spiral. Thus
the periods on our circles are all evaluations of the fixed
period matrices, via arcs and phases. This places us directly
in the sequence ring.

Now compare locally in p-adic tests. On a branch the arcs agree
under g. Our bounded sequence matrix therefore recovers exactly
the representation matrix between the frames; in particular
it is integral in the boundary sense.

By disk descent we deduce that a pole-cleared transport is
itself integral (i.e., over the band base ring).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Hodge Disk Module Filter Function
open scoped Topology

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
open BSD.P3

namespace Disk

lemma pcomp_local [IsLocalRing R] [Nontrivial (PComp p R)] : IsLocalRing (PComp p R) := by
  refine .of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨a,h⟩ := PComp.approx p x 1
  rw [pow_one] at h
  have tr {y z : PComp p R} (d : (p : PComp p R) ∣ y-z) (u : IsUnit z) : IsUnit y := by
    obtain ⟨w,e⟩ := u.exists_right_inv
    have := Ideal.mem_jacobson_bot.mp
      (IsAdicComplete.le_jacobson_bot (pIdeal p _) (Ideal.mem_span_singleton.mpr d)) w
    rw [sub_mul, e, sub_add_cancel] at this
    exact isUnit_of_dvd_unit (dvd_mul_right ..) this
  exact (IsLocalRing.isUnit_or_isUnit_one_sub_self a).imp (fun u => tr h (u.map _))
    (fun u => tr (by rw [map_sub, map_one, sub_sub_sub_cancel_left, ← neg_sub]; exact dvd_neg.mpr h) (u.map (PComp.of p)))

lemma dvd_by_local (hp : IsRegular (p:R)) (a : R) (n : ℕ)
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] [IsAdicComplete (pIdeal p S) S],
      IsRegular (p:S) → ∀ f : R →+* S, (p:S)^n ∣ f a) :
    (p:R)^n ∣ a := by
  rw [← Ideal.mem_span_singleton]
  refine Ideal.mem_of_localization_maximal fun P _ => ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_pow, map_natCast,
    ← PComp.pow_dvd_of_iff]
  let f := algebraMap R (Localization.AtPrime P)
  have reg : IsRegular (p : Localization.AtPrime P) := by
    rw [isRegular_iff_mem_nonZeroDivisors, ← map_natCast f]
    exact IsLocalization.nonZeroDivisors_le_comap P.primeCompl _ hp.mem_nonZeroDivisors
  rcases subsingleton_or_nontrivial (PComp p (Localization.AtPrime P)) with h' | h'
  · exact ⟨0, Subsingleton.elim ..⟩
  let := pcomp_local (p := p) (R := Localization.AtPrime P)
  exact h (PComp.isRegular p reg) ((PComp.of p).comp f)

lemma integral_by_local (hp : IsRegular (p:R)) (x : InvertP p R)
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] [IsAdicComplete (pIdeal p S) S],
      IsRegular (p:S) → ∀ f : R →+* S, InvertP.map p f x ∈ (algebraMap S (InvertP p S)).range) :
    x ∈ (algebraMap R (InvertP p R)).range := by
  obtain ⟨n,a,e⟩ := InvertP.clear p x
  have d : (p:R)^n ∣ a := by
    apply dvd_by_local hp
    intro S _ _ _ hs f
    obtain ⟨b,k⟩ := h hs f
    exact ⟨b, InvertP.injective p hs (by rw [← InvertP.map_algebraMap, ← e, map_mul, map_pow,
      map_natCast, map_mul, k, map_pow, map_natCast])⟩
  obtain ⟨a,rfl⟩ := d
  rw [map_mul, map_pow, map_natCast] at e
  exact ⟨a, ((InvertP.isUnit_p ..).pow n).mul_left_cancel e.symm⟩

end Disk

namespace MatRep.Duet

variable {u : Band p R} {d : X.Duet u} (o : Dir) (n : ℕ)

abbrev port (d : X.Duet u) (o : Dir) := o.dest 0 d.shift.phase

lemma proj_port (d : X.Duet u) :
    u.horizon.proj n (d.port o) =
      (p:u.rimN n)^u.m n * u.rim (u.stage n) (d.log o (u.stage n)) := by
  cases o
  · simp [port, log]
  · exact d.shift.proj n

namespace Match
variable (s : d.Match)

def plume (s : d.Match) (o : Dir) : MIso ι ι u.horizon.RatB :=
  (s.seed o).columnST (u.cris o) (u.horizon.inc (d.port o))

lemma proj_plume :
    (s.plume o).map (u.horizon.projR n) =
      ((s.spiral (u.m n)).seed o).clouds (u.stage n) (u.pullMer n o)
        (u.rim _ (d.log o _)) := by
  rw [plume, Seed.map_columnST, Horizon.projR_inc, Band.proj_cris, Seed.clouds, spiral_seed,
    ← Seed.spiral_add, show -(u.stage n).j + (u.m n:ℤ) = 0 from neg_add_cancel _, Seed.spiral_zero, proj_port,
    Cut.qscale, show (p:ℚ_[p])^(u.stage n).j = _ from zpow_natCast _ (u.m n), map_pow, map_natCast, map_pow, map_natCast, map_pow, map_natCast]

/-- Sequence evaluating to gauge. -/
def seq (s : d.Match) (A : X.Desk) (o : Dir) :=
  (s.plume o).symm * A.B.map (u.horizon.inc.comp (u.mer o))

lemma proj_seq (A : X.Desk) :
    ((s.seq A o).map (u.horizon.projR n)).val =
      ((s.spiral (u.m n)).panel (u.access n) A o).map (u.rim _) := by
  have mer : (u.horizon.projR n).comp (u.horizon.inc.comp (u.mer o)) =
      (u.pullMer n o).comp (u.stage n).mer := by
    rw [← RingHom.comp_assoc, ← Band.proj_mer,
      RingHom.ext (f := (u.horizon.projR n).comp _) (Horizon.projR_inc _ _)]
  have pu : (u.rim _).comp ((u.access n).hp o) =
      (u.pullMer n o).comp (u.stage n).inc :=
    RingHom.ext fun x => (Hole.rim_disc ..).trans (u.pullMer_inc n o x).symm
  rw [seq, MIso.map_mul, MIso.map_symm, MIso.map_map, mer, MIso.val_mul,
    panel, Desk.map_gauge, pu, proj_plume,
    ← A.clouds_gauge ((s.spiral (u.m n)).seed o) _ _ (u.rim _ (d.log o _)),
    MIso.val_symm, MIso.inv_val_mul]
end Match

abbrev intMap (u : Band p R) := u.horizon.of.comp (u.x.comp (algebraMap ℤ_[p] _))

namespace Match
variable (s : d.Match)

section
variable [IsLocalRing S] [IsAdicComplete (pIdeal p S) S] (hs : IsRegular (p:S))
    (f : u.horizon.B →+* S)
    {g : Gp p} (hg : u.Near (u.shadow f) g) (gl : g ∈ d.labels.L)
include hs hg gl

lemma plume_match :
    (s.plume .toX).map (InvertP.map p f) =
      (X.actIso g).map ((algebraMap S (InvertP p S)).comp (f.comp (intMap u))) *
        (s.plume .toY).map (InvertP.map p f) := by
  let c (o : Dir) := (InvertP.map p f).comp (u.cris o)
  have ac o (a : ACris p) :
      c o (algebraMap _ _ a) = algebraMap _ _ (f (u.arc o a)) := by
    rw [RingHom.comp_apply, Band.cris_acris, InvertP.map_algebraMap]
  let b := c .toX (errorST g)
  let F := BST.lift (c .toX) 0
  have env : F.comp (galST g) = BST.lift (c .toY) b := by
    apply BST.hom_ext_cris
    · refine RingHom.congr_fun (BCris.hom_ext ((F.comp _).comp _) ((BST.lift _ _).comp _) ?_)
      intro z
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, galST_cris,
        BST.lift_cris]
      rw [BST.lift_cris, ← algebraMap.smul', ac, ac, hg.arc_eq hs]
    · rw [RingHom.comp_apply, galST_lambda, map_add]
      unfold F
      rw [BST.lift_lambda, BST.lift_lambda, BST.lift_cris, zero_add]
  have e : (s.plume .toY).map (InvertP.map p f) = (s.seed .toY).columnST (c .toY) b := by
    rw [plume, Seed.map_columnST]
    rcases d.sound with cr | tr
    · exact Seed.cris_columnST _ cr ..
    rw [port, Dir.dest_toY, InvertP.map_algebraMap, tr.arc hs f hg, ← ac]
    have t : algebraMap _ (BCris p) (ACris.t p) = BCris.t p :=
      BCris.inj p (by rw [← IsScalarTower.algebraMap_apply, ACris.algebraMap_t, BCris.algebraMap_t])
    rw [algebraMap.smul, t]; rfl
  have i : F.comp (algebraMap ℤ_[p] _) = (algebraMap S _).comp (f.comp (intMap u)) := by
    let := (f.comp (intMap u)).toAlgebra
    ext z
    unfold F
    rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply ℤ_[p] (BCris p),
      BST.lift_cris, IsScalarTower.algebraMap_apply ℤ_[p] (ACris p), ac]
    exact congrArg _ (commutes_padic (f.comp (u.arc .toX)) z)
  rw [e, plume, Seed.map_columnST, port, Dir.dest_toX, map_zero, map_zero]
  change (s.seed .toX).P.map F = _
  rw [← s.xy g gl, Seed.move_P, moveST, MIso.map_mul, MIso.map_map, i, MIso.map_map, env]; rfl

end
end Match

def actionSeq (X : LocalRep p ι) (u : Band p R) (g : Gp p) (o : Dir) :=
  (o.dest (X.actIso g) (X.actIso g).symm).map (intMap u)

lemma Match.plume_change (s : d.Match) (o : Dir)
    [IsLocalRing S] [IsAdicComplete (pIdeal p S) S] (hs : IsRegular (p:S))
    (f : u.horizon.B →+* S) {g : Gp p} (hg : u.Near (u.shadow f) g) (gl : g ∈ d.labels.L) :
    (s.plume o).map (InvertP.map p f) =
      (actionSeq X u g o).map ((algebraMap S (InvertP p S)).comp f) *
        (s.plume o.rev).map (InvertP.map p f) := by
  cases o
  · rw [s.plume_match hs f hg gl]; rfl
  · rw [Dir.rev_toY, s.plume_match hs f hg gl, actionSeq, MIso.map_map,
      RingHom.comp_assoc, Dir.dest_toY, MIso.map_symm, MIso.symm_mul_mul]

namespace Scene

variable (e : d.Scene) (s : d.Match)

/-- Boundary sequence for transport. -/
def call :=
  (s.seq e.dst e.o).symm * s.seq e.src e.o.rev

/-- Formula in terms of an individual Galois element. -/
def graph (g : Gp p) :=
  (e.dst.B.map (u.mer e.o)).symm * actionSeq X u g e.o * e.src.B.map (u.mer e.o.rev)

lemma proj_call :
    ((e.call s).map (u.horizon.projR n)).val =
      (e.play (u.access n)).map (u.rim _) := by
  apply ((s.seq e.dst e.o).map (u.horizon.projR n)).val_mul_cancel
  rw [← MIso.val_mul, ← MIso.map_mul, call, MIso.mul_symm_mul, Match.proj_seq, Match.proj_seq,
    ← Matrix.map_mul, play_eq]

lemma local_call [IsLocalRing S] [IsAdicComplete (pIdeal p S) S] (hs : IsRegular (p:S))
    (f : u.horizon.B →+* S) {g : Gp p} (hg : u.Near (u.shadow f) g) (gl : g ∈ d.labels.L) :
    (e.call s).map (InvertP.map p f) =
      (e.graph g).map ((algebraMap S (InvertP p S)).comp f) := by
  have co : (InvertP.map p f).comp u.horizon.inc = (algebraMap S _).comp f :=
    RingHom.ext (InvertP.map_algebraMap p f)
  rw [call, graph, Match.seq, Match.seq]
  simp only [MIso.map_mul, MIso.map_symm]
  rw [MIso.symm_mul, MIso.symm_symm, s.plume_change e.o hs f hg gl]
  simp only [MIso.mul_assoc, MIso.mul_symm_mul]
  simp only [MIso.map_map, ← RingHom.comp_assoc, co]

lemma integral_call : (e.call s).val.Descends u.horizon.inc := by
  refine .of_entry fun i j => integral_by_local u.horizon.regular_p _ ?_
  intro S _ _ _ hs f
  obtain ⟨g,gl,hg⟩ := d.labels.covered.exists_label f
  exact ⟨f ((e.graph g).val i j), congrArg (fun M => M.val i j) (e.local_call s hs f hg gl).symm⟩

/-! ## Descent -/

omit [Fintype ι] [DecidableEq ι] in
lemma descent (x : Matrix ι ι u.horizon.B)
    (y : ∀ c : Cut p, u.Access c → Matrix ι ι (u.D c))
    (proj : ∀ n, x.map (u.horizon.proj n) = (y _ (u.access n)).map (Rim.disc p _))
    (compat : ∀ {c k : Cut p} (le : k.a ≤ c.a) (a : u.Access c) (b : u.Access k),
      (y c a).map (u.res le) = y k b) :
    ∃ T : Matrix ι ι R, T.map u.horizon.of = x ∧ ∀ c a, T.map (u.of c) = y c a := by
  have each i j :
      ∃ t : R, u.horizon.of t = x i j ∧ ∀ n, u.of _ t = y _ (u.access n) i j :=
    u.horizon.descend _ _ (fun n => congrArg (· i j) (proj n))
      (fun _ _ le => congrArg (· i j) (compat (u.stage_mono le) (u.access _) (u.access _)))
  choose t tx ty using each
  refine ⟨Matrix.of t, Matrix.ext tx, fun c a => ?_⟩
  obtain ⟨n,le⟩ := u.cofinal c
  rw [← compat le (u.access n) a]
  exact Matrix.ext fun i j => (u.res_of le (t i j)).symm.trans (congrArg _ (ty i j n))

/-- Boundary identification on the branch. -/
def Answers (w : R) (P : Matrix ι ι R) : Prop :=
  ∀ {S : Type} [CommRing S] [IsLocalRing S] [IsAdicComplete (pIdeal p S) S],
    IsRegular (p:S) → ∀ (f : u.horizon.B →+* S) {g}, u.Near (u.shadow f) g → g ∈ d.labels.L →
    P.map (f.comp u.horizon.of) =
      f (u.horizon.of w) • ((e.graph g).map f).val

theorem solve {w : R} (h : d.Anchor w) :
    ∃ P, e.Whole w P ∧ e.Answers w P := by
  obtain ⟨s⟩ := e.has
  obtain ⟨x,k⟩ := e.integral_call s
  choose y l using fun (c : Cut p) (a : u.Access c) => e.pole a h
  have proj n : x.map (u.horizon.proj n) = (e.play (u.access n)).map (u.rim _) := by
    have f : (u.horizon.projR n).comp u.horizon.inc = u.horizon.proj n :=
      RingHom.ext (u.horizon.projR_inc n)
    rw [← f, ← map_chain, k, ← MIso.val_map, proj_call]
  refine (descent (u.horizon.of w • x) y ?px ?cx).elim ?_
  · intro n
    have r : (u.rim (u.stage n)).comp (u.punct _) = Rim.disc p _ :=
      RingHom.ext (Hole.rim_disc p _)
    rw [map_scale, proj, Horizon.proj_of, ← r, ← map_chain, l, map_scale, Hole.rim_of]
  · intro c k le a b
    apply Matrix.map_injective (u.punct_inj k)
    dsimp only
    have r : (u.resH le).comp (u.punct _) = (u.punct k).comp (u.res le) :=
      RingHom.ext (u.resH_punct le)
    rw [map_chain, ← r, ← map_chain, l, l, map_scale, Band.resH_hole, res_play]
  · rintro P ⟨seq,reg⟩
    refine ⟨P, fun {c} a => ?_, ?_⟩
    · rw [show u.hole c = (u.punct c).comp (u.of c) from rfl, ← map_chain, reg c a, l]; rfl
    intro S _ _ _ hs f g hg gl
    have co : (InvertP.map p f).comp u.horizon.inc = (algebraMap S _).comp f :=
      RingHom.ext (InvertP.map_algebraMap p f)
    have eq : x.map f = ((e.graph g).map f).val := by
      apply Matrix.map_injective (InvertP.injective p hs)
      dsimp only
      rw [map_chain, ← co, ← map_chain, k, ← MIso.val_map, e.local_call s hs f hg gl]
      rfl
    rw [← map_chain, seq, map_scale, eq]

end Scene
end MatRep.Duet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
