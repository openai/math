module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Ready

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

@[internal] def plain (a : z.Reg) : z.Voices a := ★(Voice.std _)

namespace Batch

variable (x : Batch a)

abbrev rate (ω : Oracle.Eye) := x.stage.rate ω

theorem rate_le (h : x.Ready) (ω : Oracle.Eye) : x.rate ω ≤ z.G.res (z.sz a) := by
  refine (h.rate_reads ω).le (reads_const (by trop)) h.on ?_
  fqstd
  rintro w ⟨m,p,_,k⟩
  rw [x.vol]
  refine Finset.sum_le_sum fun i _ => p.cap _ ?_
  obtain ⟨_,t,e⟩ := k i; rwa [Catalog.Slot.key.inj e]

@[internal] def duet (r : z.Voices a) : Scan (x.stage.prod x.stage) :=
  ★(⟨_,fun u => r.code u.1 - r.code u.2⟩)

/-- Voice flatness via entropy of difference, all Eyes. -/
def Clear (r : z.Voices a) :=
  x.Ready ∧ ∀ ω, (x.duet r).h ω ≤ x.rate ω

variable {x}

theorem Clear.sings {r} (h : x.Clear r) : x.Sings r := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show rawShape (x.slot r).tag = a.val from by standardize; rfl]
    exact a.property
  · intro ω d md
    let t := raw (x.slot r).tag d
    have e : t.stage = x.stage := by standardize; rfl
    have k : t.Ready := ⟨by rw [e]; exact h.1, fun i => by
      rwa [show t.start i = d from by standardize; rfl]⟩
    refine ⟨k,k,Link.timely_refl _,?_⟩
    change (Link.refl t).mix.h ω ≤ t.rate ω
    rw [Bed.rate,e]
    refine le_trans (le_of_eq ?_) (h.2 ω)
    apply Scan.marginal _ _ _ (k.prod k).sound
    standardize
    exact ⟨_,.of_reindex (.swap ..),fun _ _ => Iff.rfl⟩
  · rw [show (x.slot r).time = 0 from by standardize; rfl]
    exact z.G.mod_zero

@[internal] def cells (x : Batch a) :
    x.stage.idx ⟶ᵢ scans (x.stage.prod x.stage) :=
  ★(fun i => ⟨_,fun u j => x.coords (u.1 j - u.2 j) i⟩)

theorem cell_le (h : x.Ready) (ω : Oracle.Eye) (i) :
    Scan.h ω (x.cells i) ≤ (x.stage.atSlot i).rate ω := by
  -- compare to singleton-duet price
  let c : Stage z := ★[F := z.f]((Bundle.single F.C.tokens (x.l.slot i)).ctx)
  let f : Scan (c.prod c) := ★(⟨_,fun u j => u.1 j-u.2 j⟩)
  have m : Scan.Marginal (x.cells i) f := by
    fqstd
    let y := Bundle.single F.C.tokens (x.l.slot i)
    have p : Ctx.Project x.ctx y.ctx (fun u j => x.coords (u j) i) :=
      ⟨⟨fun _ => i,fun _ _ _ => rfl⟩,fun _ => rfl,fun _ _ => rfl⟩
    refine ⟨_,p.prod p,?_⟩
    simp
  rw [Scan.marginal _ _ _ (Stage.Sound.prod h h) m, x.at_eq]
  have k : (c.prod c).Sound := (Stage.Sound.prod h h).project (by
    standardize with m; obtain ⟨_,p,_⟩ := m; exact ⟨_,p⟩)
  refine (f.recOne ω k).reads.ale ((h.active i).awake.reads ω) h.on ?_
  intro w hw
  have : f.one.reader w ≤ (x.tok i).slot.reader w +
      (z.M⁻¹ + (x.tok i).size / z.Gbig) := by
    fqstd with hw
    obtain ⟨_,p,_,k⟩ := hw
    obtain ⟨_,t,e⟩ := k i
    replace e := Catalog.Slot.key.inj e; subst_vars
    let y := Bundle.single F.C.tokens (x.l.slot i)
    exact le_trans (le_of_eq ((Bundle.diff_tap y y).cost (v:=none)
      (F.reader.blanket w).toInvariant).symm) (p.abs_self _ t)
  trop [(h.active i).size]

/-- Plain voice works: entropy subadditivity, singleton absorption. -/
theorem Ready.clear (h : x.Ready) : x.Clear (plain a) := by
  have := h.small
  let c := Stage.Sound.prod h h
  refine ⟨h,fun ω => (Scan.many_le ω _ x.cells c ?_).trans ?_⟩
  · standardize
    intro s t k
    exact funext fun j => x.coords.injective (funext fun i => congrFun (k i) j)
  · rw [rate,Stage.rate,(h.sum_reads ω).score_eq]
    refine Scale.sum_mono ?_ ?_ (cell_le h ω)
    · change Legal fun i => Scan.hs ω (x.cells i) c; legal
    · legal_intro P i hi
      exact plot_reads (r := fun p => (x.stage.atSlot (i p)).reader) (by legal)
        fun p => (h.awake _).reads ω

theorem Ready.sings (h : x.Ready) : x.Sings (plain a) := h.clear.sings
