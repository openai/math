module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Chalice
import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue

/-!
# Exact bonds and resetting matched clips
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open scoped _root_.Topology

variable {g : Gear} {Y : g.N} {L : Shelf g.c}

def Par (L : Shelf g.c) (t : Gift g Y) : Prop :=
  ∃ b, Reserves L t b ∧ b.loss t = 0

lemma par_stock (h : Stock (g := g) L) (P : g.c.Cut Y) (sal : L.sal P) :
    ∃ x, Par L (⟨x,P⟩ : Gift g Y) := by
  obtain ⟨x, hx⟩ := Shop.issue h.ready g.c.unit_rank (L.wr sal _)
  exact ⟨x,⟨_,g.c.wr P (tUnit _)⟩,⟨hx.dives.rank,sal,hx⟩,dist_self _⟩

lemma wr_rope (P Q : g.c.Cut Y) {E : g.N} (h : g.c.rank E = 1) :
    dist (g.c.wr P E) (g.c.wr Q E) = dist P Q :=
  show gap _ _ + gap _ _ = gap P Q + gap Q P from
    congrArg₂ (· + ·)
      ((gap_wr ..).trans (by rw [h,mul_one]))
      ((gap_wr ..).trans (by rw [h,mul_one]))

lemma reel_loss {t : Gift g Y} {b} (r : Reserves L t b) (P : g.c.Cut Y) :
    b.loss ⟨t.sp,P⟩ ≤ dist P t.clip + b.loss t := by
  rw [← wr_rope _ _ r.tenant.rank]
  exact dist_triangle _ _ _

section
variable {I : Type} (U : UFrame I) {g : I → Gear} {Y : ∀ i, (g i).N}
    (L : ∀ i, Shelf (g i).c)

def NearPar (t : ∀ i, Gift (g i) (Y i)) : Prop :=
  ∃ b : ∀ i, Bond (g i) (Y i), (∀ i, Reserves (L i) (t i) (b i)) ∧
    Tendsto (fun i => (b i).loss (t i)) U.f (𝓝 0)

variable {U L}
lemma NearPar.reset {t : ∀ i, Gift (g i) (Y i)} (h : NearPar U L t)
    (P : ∀ i, (g i).c.Cut (Y i))
    (sal : ∀ i, (L i).sal (P i))
    (d : Tendsto (fun i => dist (P i) (t i).clip) U.f (𝓝 0)) :
    NearPar U L (fun i => ⟨(t i).sp,P i⟩) := by
  obtain ⟨b, r, l⟩ := h
  refine ⟨b, fun i => ⟨(r i).rank,sal i,(r i).tenant⟩,
    squeeze_zero (fun _ => dist_nonneg) (fun i => reel_loss (r i) _) ?_⟩
  simpa only [add_zero] using d.add l

end

section
open Showroom Low Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    {d : ℝ} {hd : 0 < d} {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
    {V : UFrame M} {S : Slots B D V} {a : Band D}
    {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
    {R : Stage B} {T : Theater L R} [U.CI] [W.CI]
    {k : T.Back} {v : L.Valid P} {r : W.Reindex U} {z : a.Ends J}
    {Y : (eve L U).N}

lemma Charter.offer {t : Vouch k hd Y} (h : Charter v t) (full : (east k).Full)
    {ps} (want : (k.sight v r z).Matches hd t.clip ps) :
    ∃ ts : East k hd r Y,
      (∀ j, (ts j).clip = ps j) ∧ Shines v r z t ts ∧
      NearPar W (fun _ => shelf (east k) hd) ts := by
  obtain ⟨ts,s,n⟩ := h.ep r z
  refine ⟨fun j => ⟨(ts j).sp,ps j⟩, fun _ => rfl, ⟨want,s.matches_sp⟩, ?_⟩
  have n' : NearPar W (fun _ => shelf (east k) hd) ts := n
  exact n'.reset ps (fun _ => full _ _) (unique_match want s.matches_clip)

end

namespace Coffer
open PIT Supply Emission Lander

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {σ : Type} {O : Pillar.Orchard σ}
    {B : Backdrop} {g : Foundry B S} {f : Face}

section
variable {I : Type} {U : UFrame I} {T : Theme I}
    {r : Run g.costumer T} {m : T.Records}
    (b : Coffer r m U f O) (c : Cabinet r O)

def Hedged : Prop :=
  ∃ n : Notes r O, (∀ i a w, Reserves (r.locker i).shelf (c i a w) (n i a w)) ∧
    ∀ t β a, tiny (b.period.wallet t β).crate (due c n a β m)

def TrueWorth : Prop :=
  ∀ᶠ t in U.f, ∀ β, b.period.ok t β → ∀ a, O.Live (b.period.pigment β) a →
    (b.period.wallet t β).crate.Room a → (b.period.wallet t β).crate.Full a (cut b c a t β)

lemma backed (h : b.Hedged c) (worth : b.TrueWorth c) :
    ∃ n, b.Backed c n := by
  obtain ⟨n,s,l⟩ := h
  exact ⟨n,s,worth.mono fun t v β hb a ha room => ⟨v β hb a ha room,l t β a⟩⟩

lemma hedged (h : ∀ i a w, Par (r.locker i).shelf (c i a w)) :
    b.Hedged c := by
  unfold Par at h
  choose n s l using h
  refine ⟨n,s,fun t β a => ?_⟩
  simp only [tiny, Small, due, l, zero_div]
  exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩

end

variable {I : Type} {J : I → Type} {V : UFrame (Sigma J)}
    (W : ∀ i, UFrame (J i))

private lemma small_bind (U : UFrame I) {l p : Sigma J → ℝ}
    (st : ∀ i, ∃ r, ∀ j, p ⟨i,j⟩ = r)
    (loss : ∀ i, Tendsto (fun j => l ⟨i,j⟩) (W i).f (𝓝 0)) :
    Tendsto (fun k => l k / p k) (U.bind W).f (𝓝 0) := by
  intro s hs
  change ∀ᶠ k in (U.bind W).f, l k / p k ∈ s
  change ∀ᶠ i in U.f, ∀ᶠ j in (W i).f, l ⟨i,j⟩ / p ⟨i,j⟩ ∈ s
  refine .of_forall fun i => ?_
  obtain ⟨r,e⟩ := st i
  simp_rw [e]
  have h := (loss i).div_const r
  rw [zero_div] at h
  exact h hs

variable {T : Theme (Sigma J)} {r : Run g.costumer T} {m : T.Records}
    (b : Coffer r m V f O) (c : Cabinet r O)

lemma hedged_bind
    (year : ∀ t, ∃ U : UFrame I, b.period.year t = U.bind W)
    (spot : ∀ i β, ∃ w, ∀ j, aim m ⟨i,j⟩ β = w)
    (flat : ∀ β k, (b.prices β k).width = 1)
    (mass : ∀ i β, ∃ r, ∀ j, (b.prices β ⟨i,j⟩).mass = r)
    (unit : ∀ i β, ∃ r, ∀ j, (b.prices β ⟨i,j⟩).unit = r)
    (h : ∀ i a w, NearPar (W i) (fun j => (r.locker ⟨i,j⟩).shelf)
      (fun j => c ⟨i,j⟩ a w)) :
    b.Hedged c := by
  unfold NearPar at h
  choose n s l using h
  let N : Notes r O := fun k a w => n k.1 a w k.2
  refine ⟨N,fun k a w => s k.1 a w k.2, fun t β a => ?_⟩
  obtain ⟨U,e⟩ := year t
  have lim (i) : Tendsto (fun j => due c N a β m ⟨i,j⟩) (W i).f (𝓝 0) := by
    obtain ⟨w,e⟩ := spot i β
    refine (l i a w).congr fun j => ?_
    dsimp only [due]
    rw [e]
  change Small (b.period.year t) (fun k => (b.prices β k).width)
    (fun k => (b.prices β k).mass) (fun k => (b.prices β k).unit) _
  rw [e]
  simp only [Small, flat, one_mul]
  exact ⟨small_bind W U (fun i => mass i β) lim, small_bind W U (fun i => unit i β) lim⟩

end Coffer

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
