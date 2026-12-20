module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

/-- Per-column price r (`variance` divided by column count).
Small permutation and gate costs; single-column flip costs controlled
by a constant multiple of r. -/
structure Charge (f : File) (X : Vertex → V.Flag) (r : G.R) : Prop where
  coarse : ledgerD ≤ G
  dim : V.dim = 1
  lx : Legal X
  unit (z) : (X z).Within 0 1
  pos : 0 < r
  pays : ¬ ledgerD.Tiny r.val
  var : variance X = G.res cols * r
  rename (q) : cost X (ren q) ≤ r / (G.res cols)^8
  gate (c) : cost X (align (f c)) ≤ r / (G.res cols)^8
  refresh (j b) : cost X (single j b) ≤ 2^80 * r

private theorem bills [Breeze G] (r : G.R) (rp : 0 < r) :
    let p := 100 * (G.res cols * r) / G.res steps
    8*p ≤ r / (G.res cols)^8 ∧
    G.res cols * (4*p) ≤ r / (G.res cols)^8 ∧
    G.res chunks * (200*p) ≤ 2^80 * r := by
  dsimp only
  have u := Breeze.le (G := G)
  refine ⟨by rtrop, by rtrop, ?_⟩
  have e : G.res chunks * G.res cols = 2^60 * G.res steps := by
    have h : (chunks:ℝˢ)*cols=2^60*steps := by rw [chunks_cast,steps_cast]; ring
    rw [← Scale.res_mul (by trop) (by trop), h, Scale.res_mul (by trop) (by trop),
      Scale.res_pow (by trop), Scale.res_ofNat]
  have pos : 0 < G.res steps := by rtrop
  field_simp
  linarith only [e,pos]

theorem root_le_ledger : root ≤ ledgerD := by unfold ledgerD; trop

theorem charge (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V)
    (f : File) :
    ∃ (X : Vertex → V.Flag) (r : G.R), Charge f X r := by
  obtain ⟨dim,_,c,m,big,fail⟩ := np
  have u := root_le_ledger.trans coarse
  have : Breeze G := ⟨u⟩
  let i : Col := Classical.ofNonempty
  obtain ⟨g,e⟩ := (gen_legal i f).internal
  obtain ⟨X,lx,wx,var,edge⟩ := power_law c fail dim go (room c big) (by trop)
    (by trop) (by unfold iterCap; xrtrop +cash) g
  let r := variance X / G.res cols
  have cp : 0 < G.res cols := by rtrop only [u]
  have v : variance X = G.res cols * r := by unfold r; field_simp
  have rp : 0 < r := div_pos (by trop only [var]) cp
  have pay : ¬ ledgerD.Tiny r.val := by
    unfold ledgerD at *
    rtrop only [coarse,big,m,var,v]
  have h : ravg (fun z => cost X (gen i f z)) ≤ 100 * (G.res cols * r) / G.res steps := by
    rw [e, ← v, le_div_iff₀ (by rtrop only [u]), mul_comm]
    exact edge
  obtain ⟨A,B,D⟩ := split lx i f h
  obtain ⟨a,b,d⟩ := bills r rp
  exact ⟨X,r,coarse,dim,lx,wx,rp,pay,v,
    fun _ => (A _).trans a, fun _ => (B _).trans b, fun _ _ => (D _ _).trans d⟩
