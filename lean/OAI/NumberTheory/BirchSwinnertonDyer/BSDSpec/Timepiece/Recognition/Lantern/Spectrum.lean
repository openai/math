module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Periodic

/-!
# Normalized diagrams: descent by the spectrum

Normalized means: at each level, the anchor s acts by pure power
after any sufficiently divisible number of steps.
This condition survives coefficient change. The equation with s
also bounds the solution coefficients in finite fields at points, uniformly
for a fixed input. We descend the pointwise solutions by compactness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern

open Filter Function
open scoped LaurentSeries
open BSD BSD.P3 BSD.P3.Timepiece BSD.Common.Hodge
open WeilGroup Cyc Hub

variable {p : Nat.Primes} {W : Subgroup (WeilGroup p)} {g f : WeilGroup p}
  {H K U : Level p} {σ : J p}
  {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]

  {D : Board W R} {D' : Board W S} {u : R →+* S} {s : Script p R}

/-- At this period: central and acts by pure power. -/
structure Pure (D : Board W R) (H : Level p) (m : ℕ) : Prop where
  central : Central H (anchor p ^ m)
  cross : Cross W (anchor p ^ m) H H
  value : mv D (anchor p ^ m) H H (T R) = T R ^ ((p : ℕ)^m)

def Normal (D : Board W R) : Prop :=
  ∀ H, ∀ᶠ m in periods, Pure D H m

theorem subst_period (D : Board W R) {m : ℕ} (c : Cross W (anchor p^m) H H)
    (st : Stable H (anchor p^m)) :
    Substitution ((p : ℕ)^m) (mv D (anchor p^m) H H) := by
  simpa [st.turn, deg_anchor] using subst_turn D c.mem c.deg H

namespace Pure

variable {m : ℕ}

theorem subst (h : Pure D H m) :
    Substitution ((p : ℕ)^m) (mv D (anchor p ^ m) H H) :=
  subst_period D h.cross h.central.stable

theorem map (h : Pure D H m) (push : Push u D D') : Pure D' H m := by
  refine ⟨h.central,h.cross,?_⟩
  rw [← push.param h.cross,h.value,map_pow,send_T]

variable [CharP R p]

theorem periodic (h : Pure D H m) (x : R⸨X⸩) :
    mv D (anchor p ^ m) H H x = x ^ ((p : ℕ)^m) ↔
      ∀ i, x.coeff i ^ ((p : ℕ)^m) = x.coeff i := by
  rw [← h.subst.pure_frob p h.value, (h.subst.injective (pow_pos p.2.pos _)).eq_iff]
  rw [eq_comm,HahnSeries.ext_iff,funext_iff]
  simp only [send_coeff,iterateFrobenius_def]

/-- Uniform bound, independent of solution (or of further coefficient change). -/
theorem on_script (h : Pure D H m) (hs : Solution D s) (x : stage H)
    (hx : gal (anchor p ^ m) • (x : Tilt p) = x) :
    ∀ i, (s H x).coeff i ^ ((p : ℕ)^m) = (s H x).coeff i := by
  rw [← h.periodic, ← map_pow]
  apply hs.law h.cross
  rw [twist_anchor_pow,hx]
  rfl

end Pure

namespace Normal

theorem map (h : Normal D) (push : Push u D D') : Normal D' :=
  fun H => (h H).mono fun _ p => p.map push

theorem pull (h : Normal D') (push : Push u D D') (hu : Injective u) : Normal D := by
  intro H
  filter_upwards [h H] with m hm
  refine ⟨hm.central, hm.cross, send_injective hu ?_⟩
  rw [push.param hm.cross,hm.value,map_pow,send_T]

variable [CharP R p]

theorem on_script (h : Normal D) (hs : Solution D s) (x : stage H) (i) :
    Recur p ((s H x).coeff i) := by
  obtain ⟨m,pos,hm,hx⟩ := (eventually_pos.and
    ((h H).and (eventually_fixed (stage_sub H x.property)))).exists
  exact ⟨m,pos,hm.on_script hs x hx i⟩

/-- Commuting with pure substitutions. -/
theorem on_arrow (h : Normal D) (hw : Admits W) (hg : Cross W g H K) (i) :
    Recur p ((mv D g H K (T R)).coeff i) := by
  obtain ⟨m,pos,hH,hK⟩ := (eventually_pos.and ((h H).and (h K))).exists
  refine ⟨m,pos,(hK.periodic _).mp ?_ i⟩
  exact (D.square hw hg hH.cross.mem hH.cross.deg hH.central hK.central.stable _).trans
    (by change mv D g H K (mv D _ H H _) = _; rw [hH.value,map_pow])

end Normal

/-- The single case over the residue field k. -/
def AtPoints (W : Subgroup (WeilGroup p)) : Prop :=
  ∀ D : Board W (k0 p), Normal D → Solved D

private theorem on_stone (hw : Admits W) (base : AtPoints W) (h : Normal D)
    [CharP R p] (recur : ∀ x : R, Recur p x)
    {Z : Type*} [TopologicalSpace Z] {pt : Z → R →+* k0 p} (st : Stone pt) :
    Solved D := by
  -- Push first to all periodic functions.
  have : CharP (Z → k0 p) p := charP_of_injective_ringHom (f := RingHom.pi pt)
    (fun _ _ e => st.sep _ _ (congrFun e)) _
  let B := per p (Z → k0 p)
  let j : R →+* B := (RingHom.pi pt).codRestrict _ (fun x => (recur x).map _)
  let eval (P : Z) := (Pi.evalRingHom _ P).comp B.subtype
  have sep x y (e : ∀ P, eval P x = eval P y) : x = y := Subtype.ext (funext e)
  have inj : Injective j := fun _ _ e => st.sep _ _ (fun P => congrArg (eval P) e)
  obtain ⟨D',pushj⟩ := push hw j D
  -- Solve after each point; mere solutions over B are locally constant by uniqueness.
  choose fiber pushpt using (fun P => push hw (pt P) D)
  have push_eval P : Push (eval P) D' (fiber P) := pushj.triangle (pushpt P)
  have solved P : Solved (fiber P) := base _ (h.map (pushpt P))
  apply (solved_pull inj pushj ?_).mpr
  · apply solved_by_sep sep push_eval solved
    choose t ht using (fun P => ExistsUnique.exists (solved P))
    refine (create sep push_eval ht ?_).imp (fun _ => And.left)
    intro H x n
    obtain ⟨m,pos,hm,hx⟩ := (eventually_pos.and
      ((h H).and (eventually_fixed (stage_sub H x.property)))).exists
    exact ⟨⟨fun P => (t P H x).coeff n, m,pos,
      funext fun P => (hm.map (pushpt P)).on_script (ht P) x hx n⟩,fun _ => rfl⟩
  · intro s hs H x n
    apply st.descend j p per_recur eval (fun _ => rfl) sep
    intro P g eq
    have across : Push g D' (fiber P) := pushj.triangle (by rw [eq]; exact pushpt P)
    have e := ExistsUnique.unique (solved P) (across.solution hs) ((push_eval P).solution hs)
    exact congrArg (fun z => z.coeff n) (DFunLike.congr_fun (congrFun e H) x)

/-- Any normalized system over a coefficient ring containing k. -/
theorem by_points (hw : Admits W) (base : AtPoints W) (h : Normal D)
    [CharP R p] (k : k0 p →+* R) : Solved D := by
  -- Restrict the diagram and solutions to periodic coefficients.
  have inj : Injective (per p R).subtype := Subtype.val_injective
  have := local_per inj
  obtain ⟨D',hh⟩ := pull (D' := D) hw inj
    (fun _ _ _ hg i => ⟨⟨_,h.on_arrow hw hg i⟩,rfl⟩)
  apply (solved_pull inj hh
    (fun _ hs _ x i => ⟨⟨_,h.on_script hs x i⟩,rfl⟩)).mp
  obtain ⟨pt,st⟩ := spectrum p k k0.periodic
  have : CharP (per p R) p := ⟨fun n => by
    rw [← inj.eq_iff,map_natCast,map_zero,CharP.cast_eq_zero_iff R p]⟩
  exact on_stone hw base (h.pull hh inj) per_recur st

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern
