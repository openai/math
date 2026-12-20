module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Window
public import OAI.NumberTheory.EllipticRank.FQ.Bounded

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} (ω : Oracle.Eye)

@[internal] def Slot.reader (s : Slot z) : Oracle.Read :=
  ★[F := z.f](fun w => (F.reader.table w).rate s)

/-- Entropy (price for reading the symbol in isolation). -/
def Slot.rate (s : Slot z) : z.G.R := score z ω s.reader

theorem Slot.bounded (s : Slot z) : Oracle.Bounded s.reader := by
  fqstd; exact F.reader.quote_capped _

variable {t : Tok z}

theorem Tok.rate_margin (w) (h : window (.single t.slot) w) :
    0 ≤ t.slot.reader w ∧ t.slot.reader w ≤ t.size := by
  fqstd with h
  constructor
  · let c := Ctx.single F.C.tokens.Sym (.key t)
    let p := F.reader.table w
    have a : p ⟨c, none, 0, 0⟩ = 0 := h.db.zero _
    rw [← a]
    change _ ≤ p ⟨c, none, 0, Test.exact 1 id⟩
    apply (F.reader.blanket w).mono
    rw [add_zero]; exact Test.fst_le
  · rcases h with ⟨m,p,_,u⟩
    apply p.cap
    obtain ⟨s,hs,e⟩ := u ()
    rwa [Catalog.Slot.key.inj e]

theorem Slot.Awake.reads {s : Slot z} (h : s.Awake) :
    Reads z ω s.reader (s.rate ω) := by
  obtain ⟨t,u,rfl⟩ := h
  exact reads_between reads_zero (reads_const u.size) (Slot.bounded _)
    (Stage.sound_single ⟨t,u,rfl⟩).on (fun w hw => by
      simp only [iconst_apply]; exact Tok.rate_margin _ hw)

theorem Tok.Active.awake (h : t.Active) : t.slot.Awake := ⟨_,h,rfl⟩

theorem Tok.Active.rate_nn (h : t.Active) : 0 ≤ t.slot.rate ω :=
  reads_zero.le (h.awake.reads ω) (Stage.sound_single h.awake).on
    fun w hw => by rw [iconst_apply]; exact (Tok.rate_margin _ hw).1

theorem Tok.Active.rate_le (h : t.Active) : t.slot.rate ω ≤ z.G.res t.size :=
  (h.awake.reads ω).le (reads_const h.size) (Stage.sound_single h.awake).on
    fun w hw => by rw [iconst_apply]; exact (Tok.rate_margin _ hw).2

namespace Stage

@[internal] def rateRead (c : Stage z) : Oracle.Read :=
  ★[F := z.f](fun w => ∑ i, (F.reader.table w).rate (c.slot i))

/-- Sum of rates for this context. -/
def rate (c : Stage z) : z.G.R := score z ω c.rateRead

variable {c d : Stage z}

-- dependent instance Scale.sum takes Small
theorem Sound.sum_reads [z.G.Small c.idx] (h : c.Sound) :
    Reads z ω c.rateRead (Scale.sum (fun i => (c.atSlot i).rate ω)) := by
  let r : c.idx ⟶ᵢ Oracle.Read := opack fun i => (c.atSlot i).reader
  rw [show c.rateRead = sumRead r from by standardize; funext; simp; congr 1; ext; simp]
  refine reads_sum _ fun i => ?_
  rw [show r i = (c.atSlot i).reader from by standardize; rfl]
  exact (h.awake i).reads ω

theorem Sound.rate_reads (h : c.Sound) :
    Reads z ω c.rateRead (c.rate ω) := by
  have := h.small
  have r := h.sum_reads ω
  rwa [← r.score_eq] at r

theorem Sound.rate_prod (hc : c.Sound) (hd : d.Sound) :
    (c.prod d).rate ω = c.rate ω + d.rate ω := by
  refine ((hc.prod hd).rate_reads ω).eq ((hc.rate_reads ω).add (hd.rate_reads ω)) on_true ?_
  standardize; simp [Ctx.prod, Fintype.sum_sum_type]

theorem Sound.rate_pi {I : Obj.{0}} [HFinite I] [z.G.Small I]
    {c : I ⟶ᵢ contexts z} (h : ∀ i, Sound (c i)) :
    (Stage.pi c).rate ω = Scale.sum (fun i => rate ω (c i)) := by
  let r := opack fun i => rateRead (c i)
  have hr i : Reads z ω (r i) (rate ω (c i)) := by
    rw [show r i = rateRead (c i) from by standardize; rfl]
    exact (h i).rate_reads ω
  refine ((Sound.pi h).rate_reads ω).eq (reads_sum r hr) on_true ?_
  standardize; simp [Ctx.pi, Fintype.sum_sigma]
