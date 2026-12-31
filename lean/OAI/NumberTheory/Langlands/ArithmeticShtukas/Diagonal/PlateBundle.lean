module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Carousel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Vat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Flare
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.PlateTrial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Vat.Develop

/-!
# Plates in a focusing family
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac _root_.Topology
open Filter

open FundamentalCurve Border TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
    {L : T.Lock} {J J' : Type} [Finite J] [Finite J'] {X : B.R.N}
local notation "P" => L.prod J
local notation "Q" => L.prod J'
local notation "R" => T.prod J
local notation "ιₚ" => WireSys.Sub.incl (L.prodSub J)

namespace Carousel

variable {A : T.Atlas} (c : Carousel A L J J')
    {a b d t : ℝ} {u w : NNReal}

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Valid] [LevelSourceAPI] [HaveDiagLength]

variable {s : Bite T.K} (hs : s.Stable L.H)

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {G H : Stock B.R.N.op (Slots.store κ)}
  {σ : SpoolData B.R.N.op} {z : Stage σ (Slots.store κ)}

variable {O : Orchestra σ G H}
    (v : Vat M.op z (L.prod J).op (L.prod J').op O)
    (hr : v.res = c.res.op) (hi : v.inc = c.inc.op)

include hs hr hi

private theorem crossing (m : Masked A c.x c.y v.g v.k.w)
    (hd : 0 < d) (ht : 0 < t) (p : (P).pred X) :
    v.lit ht (v.res.sp ((c.plate s (t+2*d)).film d ((P).toOp _ p))) ≤
      (v.shade ht).sp ((c.plate s (t+2*d)).film (t+2*d) ((P).toOp _ p)) := by
  have shine : ∀ {X} (q : (Q).op.pred X),
      (v.shade ht).sp (c.inc.op q) = v.lit ht q :=
    fun q => hi ▸ v.shade_inc ht q
  let f : Flare c.res c.inc (Vat.port z ht).op :=
    Flare.fromOp (v.shade ht) (v.lit ht) shine (fun p q => hr ▸ v.sup_dom ht p q)
  have hab : d < t+2*d := by linarith
  have hb := hd.trans hab
  rw [hr]
  refine c.cross hs f le_rfl (s.width_mono hab.le) ?_ p
  obtain ⟨k,m⟩ := m
  intro l
  obtain ⟨w,hl,hk⟩ : ∃ w : NNReal, l ≤ w ∧ k*(t+2*d) < w := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max l (k*(t+2*d)))
    exact ⟨⟨_,Nat.cast_nonneg n⟩,(max_lt_iff.mp hn).1.le,(max_lt_iff.mp hn).2⟩
  refine ⟨w,hl,?_⟩
  change v.lit ht ((Q).toOp _ (c.res.sp (c.kernel s w d))) ≤
    (v.shade ht).sp ((P).toOp _ (c.kernel s w (t+2*d)))
  rw [← shine,c.inc.op_apply,c.turn,← v.drop_eq ht,← v.drop_eq ht]
  exact m (i := s.box hb) (j := s.box hd) rfl hab s.meas hs hk
    (A.tapeValid.neutral w.property) _ _ (c.slab_eq hs _ _) (c.slab_eq hs _ _) ht
    (by change t < ((t+2*d)-d)*s.band.lower; rw [s.lower]; linarith)

omit hs

theorem bundle [A.Unit] [G.Sound] [H.Sound]
    (wt : ∀ X, σ.mass X = len B.R.N X.unop)
    (n : TrueNorth c.x c.y v.g v.k.w)
    (m : Masked A c.x c.y v.g v.k.w)
    {S : z.I → Bite T.K} (F : Focus L.H z.U S) (hd : 0 < d) (ht : 0 < t) :
    ∃ ρ, ∃ (roll : z.I → z.Rotor (P).op t),
      Stage.Rotor.Bundle v.p v.k v.g v.ζ d ρ roll := by
  refine ⟨_,v.bundle ht hd (fun i => c.plate (S i) (t+2*d)) (fun i => (S i).mass)
    (fun i => (S i).mass_pos) (fun i => c.grade _ (by positivity) wt)
    ?_ ?_ (fun i _ p => c.crossing (F.stable i) v hr hi m hd ht p)
    (fun p _ e => c.thin F p e)⟩
  · intro i
    rw [hr,hi]
    exact c.facts (F.stable i)
  · intro b hb hb' a ha X j
    simp only [hr]
    exact c.tests wt n F hb hb' ha j

end Carousel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
