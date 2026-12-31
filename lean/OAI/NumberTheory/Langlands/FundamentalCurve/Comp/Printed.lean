module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Rosette
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.DeepFill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.StampAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Cyclo

/-! Equal-share generation for horizontal stamps. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base}
open ArithmeticIntersections.Toric
open FundamentalCurve.Toric (Spin)
variable [B.Regular] [IsDense B.R]
  [GroupingKit B.R] [∀ v : B.R.Place, v.canSpec.Good]

lemma stamp_one {w : ℝ} {H : HB B.R w} (pos : 0 < w) (h : H.Law) (l : HB.Local B H)
    {p : Nat.Primes} (hp : p.val ≠ 2) (k : ℕ) :
    Rosette (B.prime p) H.E (fun i : DyadRoot.grid k => H.pkt (.ofDyad i.val) (w / 2^k)) := by
  let := Fintype.ofFinite (DyadRoot.grid k)
  have x : 0 ≤ w / 2^k := by positivity
  have s : ∑ _ : DyadRoot.grid k, w / 2^k = w := by
    rw [Finset.sum_const, Finset.card_univ, ←Nat.card_eq_fintype_card, DyadRoot.card_grid,
      nsmul_eq_mul, Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  refine ⟨⟨h.neutral,h.rank.symm ▸ pos⟩,fun i => h.rational ..,fun i => ?_,
    covers_top.mpr (h.fill _ _ ?_ (fun _ => x) s),fun a b => covers_top.mpr ?_⟩

  · change B.R.rank _ = _
    rw [h.packet_rank,h.rank,DyadRoot.card_grid,Nat.cast_pow,Nat.cast_ofNat,
      max_eq_left x, min_eq_right (div_le_self pos.le (one_le_pow₀ (by norm_num)))]
  · exact Site.ofDyad_injective.comp Subtype.val_injective
  · have o (i : DyadRoot.grid k) := DyadRoot.over_cyclo i.property
    exact deep_fill _ fun v e =>
      l.fill v a b _ _ (fun i => Site.over_ofDyad.mpr (o i))
        (fun i j n => Site.dist_dyad v (by rw [e]; exact hp) (o i) (o j)
          (Subtype.val_injective.ne n)) (fun _ => x) s

variable [NeutralTensor B.R]
  {s : Spin} {H : HB B.R s.A}
  (pos : 0 < (s.A : ℝ)) (h : H.Law) (l : HB.Local B H)
  {G : Type} [Finite G] {S : SectorRay B G} (th : ∀ c, H.Translation S c)

include pos h l in
lemma surf_stamp {p : Nat.Primes} (hp : p.val ≠ 2) :
    Rosette (B.prime p) (s.surf H) (s.stamp H) :=
  Rosette.columns (fun _ => H.E)
    (fun _ (i : DyadRoot.grid s.k) => H.pkt (.ofDyad i.val) _) (fun _ => stamp_one pos h l hp _)

include pos h l th

lemma shelf_stamp {p : Nat.Primes} (hp : p.val ≠ 2) (pr : p ≠ S.r) (c) :
    Rosette (B.prime p) (s.shelf H S c) (s.stamp H) := by
  refine Rosette.columns (fun j => H.twist S (c j))
    (fun _ (i : DyadRoot.grid s.k) => H.pkt (.ofDyad i.val) _) (fun j => ?_)
  convert (stamp_one pos h l hp s.k).mirror ((th (c j)).mirror pr).symm
    (th _).neutral using 1
  exact funext fun i => (Mor.aid_push _).symm

lemma printed [Coherent B.R] (c) : s.Printed H S c := by
  obtain ⟨q,m,w⟩ := Nat.exists_infinite_primes (3 + S.r.val)
  let p : Nat.Primes := ⟨q,w⟩
  have n : p ≠ S.r := fun e => by
    have u : q = S.r.val := congrArg Subtype.val e
    omega
  have r := shelf_stamp pos h l th (by change q ≠ 2; omega) n c
  exact ⟨r.alive,r.rational,r.rank, top_unique (r.covers _ (le_iSup (s.stamp H))),
    fun _ pr hp t => covers_top.mp ((shelf_stamp pos h l th hp pr c).window (-t) 0)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
