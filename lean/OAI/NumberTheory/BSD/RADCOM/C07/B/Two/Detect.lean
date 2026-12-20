module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Two
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Two.Envelope
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.A.PairedBasic
import OAI.NumberTheory.BSD.RADCOM.C07.A.SyntaxBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend

/-!
# Detecting the two-pair event

Emit the envelope cut into the event kernel: its images along products
of two section maps are contained in rectangle kernels by the matched
pair rule. This suffices by lexical detection. Hence linear growth.

Assume the general results on the split product pencil and lexical cut
and its values on split diagonal widths, all supplied separately.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SecondDiff
open Cones

variable {y z : Finset ℕ}

section Depth
variable {Λ : Type*} {e : Event} {m : Pairing Λ} {B : Box}

lemma binds_mem (he : e.Valid B m.s) {i} (hi : e.Binds i) : i ∈ m.s := by
  obtain ⟨t, hit, ht, -⟩ := hi
  exact (show t.Valid B m.s from he _ ht).sub hit

lemma binds_depth (he : e.Valid B m.s) {i} (hi : e.Binds i) :
    ∃ a : ℝ, ∀ g : Grant Λ, e.Generator B m.s g → g.y i ≤ a ∧ g.z i ≤ a := by
  obtain ⟨t, hit, ht, hbind⟩ := hi
  have hv : t.Valid B m.s := he _ ht
  obtain ⟨L, hL⟩ := (Band.compact_cc (I := B.band)).bddAbove_image hv.price.level.continuousOn
  refine ⟨max (L / B.nuLo) L, fun g hg => ?_⟩
  have ha : t.Allows g := hbind (fun a => a.Allows g) hg.2
  have hc : g.cost t.s g.b.lo ≤ L := by
    have hmem : g.b.lo ∈ B.band.cc := Band.cc_mono hg.1.sub.1 Band.lo_mem_cc
    have h0 := ha (g.b.lo,0) ⟨Band.lo_mem_cc, le_rfl, g.b.h_nonneg⟩
    exact le_trans (show _ ≤ t.price.level g.b.lo by simpa [Price.surplus] using h0)
      (hL ⟨_, hmem, rfl⟩)
  have hu := hg.1.mono hv.sub
  refine ⟨le_max_of_le_left ((le_div_iff₀' B.nuLo_pos).mpr (le_trans ?_
    ((hu.y_le_cost hit _).trans hc))), le_max_of_le_right ((hu.z_le_cost hit _).trans hc)⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hg.1.sub.1.1) (hu.y _ hit)

end Depth

open HMat Sheet

theorem detectSplit {T : Tower} [T.Laws] [Pen.Steps] {S : Sheet}
    {F : Pen T S} {X : HMat ℕ → S.Cut} (hf : F.Lex) (hx : F.LexCut X)
    {A C A' C' : HMat ℕ} (h₀ : A+C ∈ F.dom) (h₁ : A'+C ∈ F.dom) (h₂ : A'+C' ∈ F.dom)
    (ha : A ≤ A') (hc : C ≤ C') {K : S.Cut} (hk : K ≤ (F.obj (A+C)).full)
    (hh : ∀ s ∈ T.H (A'-A), ∀ t ∈ T.H (C'-C),
      (F.map (A+C) (A'+C') (s*t)).map K ≤ X (A'+C')) :
    K ≤ X (A+C) := by
  intro x hxx
  refine hx.mem_of_maps hf.toDomain hf.toAct h₀ h₁ (by gcongr) (hk hxx) ?_
  intro s hs
  refine hx.mem_of_maps hf.toDomain hf.toAct h₁ h₂ (by gcongr) ((F.map_on ..).apply_mem _) ?_
  intro t ht
  have hs' : s ∈ T.H (A'-A) := by simpa using hs
  have ht' : t ∈ T.H (C'-C) := by simpa using ht
  have h := hh s hs' t ht'
  rw [mul_comm, ← hf.map_comp h₀ h₁ h₂ hs ht] at h
  exact Arr.map_le_iff.mp h x hxx

variable {T : Tower} {h : Color} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
    {B : Box} {w c K : ℝ}


structure SlotFacts [T.CoreBridge] (v : VMark T h W P) (y z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Pairing (h.curve T.E).dyadic) (e : Event) : Prop where
  lex : (v.slot z B w).gen.Lex
  mem {A C : HMat ℕ} : A.PD y → C.PD z → A + C ∈ (v.slot z B w).gen.dom
  obj {A C : HMat ℕ} : A.PD y → C.PD z →
    (v.slot z B w).gen.obj (A+C) = (v.vertical B w).gen.obj A * W.η.ob (W.horiz T.E C)
  map {A C A' C' : HMat ℕ} {s t} :
    A.PD y → C.PD z → A'.PD y → C'.PD z → s ∈ T.H (A'-A) → t ∈ T.H (C'-C) →
    (v.slot z B w).gen.map (A+C) (A'+C') (s*t) =
      (v.vertical B w).gen.map A A' s * W.η.arr (W.mark T C C' t)
  lexCut : (v.slot z B w).gen.LexCut (v.eventKer z B w m e)
  grid {A C : HMat ℕ} : A.DP y → C.DP z →
    v.eventKer z B w m e (A+C) = ((v.loom A C).net B w).event B m e

variable {v : VMark T h W P} {A A' : HMat ℕ}
  {m : Pairing (h.curve T.E).dyadic} {e : Event} {p : Pair y} {q : Pair z}
  {r b n : ℚ}

lemma vertical_obj (hv : v.Strong y c K) (ha : A.WallPD y) :
    (v.vertical B w).gen.obj A = v.q.gS A B w := by
  change W.η.ob ((W.vertex P (.slot B w)).ob (v.V.obj A)) = _
  rw [hv.obj_wall ha]
  rfl

lemma pair_y (hv : v.Strong y c K) (B w) (p : Pair y)
    (ha : A.WallPD y) (ha' : A'.DP y) {s} (hs : s ∈ T.H (A'-A))
    (g₁ g₂ : (h.curve T.E).dyadic)
    {d₁ d₂ r : ℝ} (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hr : d₁ + d₂ ≤ r) :
    ((v.vertical B w).gen.map A A' s).map (v.q.cut A B w p.row (g₁ + p.sign • g₂) r) ≤
      v.q.axes A' p.i B w g₁ d₁ ⊔ v.q.axes A' p.j B w g₂ d₂ := by
  refine (hv.map_packet_wall ha ha'.wallPD hs p.packetRow ..).trans ?_
  have hv' := ha'.wallPD.valid
  refine le_trans ?_ (hv.full.pair hv' ha'.pd ha'.diag p.hi p.hj p.ne p.hs _ _ _ _ h₁ h₂)
  exact ((hv.full.packet hv' ha'.pd p.packetRow).fan B w).anti _ hr

structure Tracks (B : Box) (m : Pairing (h.curve T.E).dyadic) (e : Event)
    (p : Pair y) (q : Pair z) : Prop where
  event : e.Valid B m.s
  binds₁ : e.Binds p.i
  binds₂ : e.Binds p.j
  mem₁ : p.i ∈ m.s
  mem₂ : p.j ∈ m.s
  tag₁ : ∀ g, m.tag p.i g = g
  tag₂ : ∀ g, m.tag p.j g = g
  axis₁ : m.j p.i = q.i
  axis₂ : m.j p.j = q.j
  sign : q.sign = p.sign

lemma cross_rect (v : VMark T h W P) (w : ℝ)
    (ht : Tracks B m e p q) (A C : HMat ℕ) (g : Grant (h.curve T.E).dyadic) :
    (v.q.gS A B w).cross (W.η.ob (W.horiz T.E C))
      (v.q.axes A p.i B w (g.g p.i) (g.y p.i) ⊔ v.q.axes A p.j B w (g.g p.j) (g.y p.j))
      (W.hjet T.E h C q.i (g.g p.i) (g.z p.i) ⊔ W.hjet T.E h C q.j (g.g p.j) (g.z p.j)) ≤
      ((v.loom A C).net B w).rect m m.s g := by
  rw [Ob.cross, Cut.sup_mul_cut, Cut.mul_sup_cut]
  let R := (v.loom A C).net B w
  have h₁ := Net.z_le_rect (n := R) (p := m) (r := g) ht.mem₁
  have h₂ := Net.z_le_rect (n := R) (p := m) (r := g) ht.mem₂
  rw [ht.axis₁, ht.tag₁] at h₁
  rw [ht.axis₂, ht.tag₂] at h₂
  exact sup_le
    (sup_le
      (Net.y_le_rect (n := R) (p := m) (r := g) ht.mem₁)
      (Net.y_le_rect (n := R) (p := m) (r := g) ht.mem₂))
    (sup_le h₁ h₂)

def Covered {Λ : Type} (B : Box) (m : Pairing Λ) (e : Event) (p : Pair y) (r : ℚ) : Prop :=
  ∀ g : Grant Λ, e.Generator B m.s g → g.y p.i + g.y p.j ≤ r ∧ g.z p.i + g.z p.j ≤ r

lemma Tracks.covered (ht : Tracks B m e p q) : ∃ r : ℚ, 0 ≤ r ∧ Covered B m e p r := by
  obtain ⟨a,ha⟩ := binds_depth ht.event ht.binds₁
  obtain ⟨b,hb⟩ := binds_depth ht.event ht.binds₂
  obtain ⟨r,hr⟩ := exists_rat_gt (max 0 (a+b))
  have h := max_le_iff.mp hr.le
  exact ⟨r, by exact_mod_cast h.1, fun g hg =>
    ⟨(add_le_add (ha g hg).1 (hb g hg).1).trans h.2,
     (add_le_add (ha g hg).2 (hb g hg).2).trans h.2⟩⟩

variable [T.Laws] [T.Levels] [T.Bridge]
  [LitMult.Arithmetic] [Tower.BaseMultAPI] [Coh.MarkerAPI] [Coh.HJetAPI]

lemma pair_z (q : Pair z) (hq : color q.i = h)
    {C : HMat ℕ} (hb : 0 < b) (hr : 0 ≤ r) (hn : r < n)
    (hc : C.DP z) (hle : q.D b n ≤ C) {t} (ht : t ∈ T.H (C - q.D b n))
    (g₁ g₂ : (h.curve T.E).dyadic)
    {d₁ d₂ : ℝ} (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hd : d₁ + d₂ ≤ r) :
    (W.η.arr (W.mark T (q.D b n) C t)).map ((q.shearMap W T.E b n).map
      (W.hjet T.E h (q.plain b n) q.i ((g₁ + q.sign • g₂ : (h.curve T.E).dyadic).val) r)) ≤
      W.hjet T.E h C q.i g₁ d₁ ⊔ W.hjet T.E h C q.j g₂ d₂ := by
  let g := fun i => if i = q.i then g₁ else g₂
  let d := fun i => if i = q.i then d₁ else d₂
  have di : d q.i = d₁ := ite_eq_left rfl
  have dj : d q.j = d₂ := ite_eq_right q.ne.symm
  have gi : g q.i = g₁ := ite_eq_left rfl
  have gj : g q.j = g₂ := ite_eq_right q.ne.symm
  simpa only [Pair.site, gi, gj, di, dj] using
    q.map_mark_pair W T hq hb hr hn hc hle ht g (d := d)
      (by rwa [di]) (by rwa [dj]) (by rwa [di, dj])

variable [W.TorComplete] [LoomTheory] [PairedThm.{0,1}] [JetLaw] [PacketRF.Pricing] [Pen.Steps]

lemma growth
    (hv : v.Strong y c K)
    (good : ∀ p ∈ P, T.E.Good p)
    (room : VMark.Room h y z)
    (valid : m.Valid y z) (signed : m.Signed)
    (facts : SlotFacts v y z B w m e)
    (track : Tracks B m e p q)
    (hb : 0 < b) :
    ∃ r : ℚ, ∃ M : ℝ, ∀ n, 0 < n → r < n →
      ((v.eventQ z B w m e).obj (p.D b n + q.D b n)).rk ≤ M * n := by
  obtain ⟨r, hr, cover⟩ := track.covered
  have hq := room.color q.hi
  obtain ⟨M, hM⟩ := envelope hv.full p q B w hq hb (r := r) (by exact_mod_cast hr)
  refine ⟨r, M, fun n hn hrn => ?_⟩
  have env := hM n hn
  obtain ⟨k, hk, hklen, hall⟩ := env.big
  have ha := p.wall hb hn
  have hc := q.wall hb hn
  have m₀ := facts.mem ha.toPD hc.toPD
  have obj := facts.obj ha.toPD hc.toPD
  rw [vertical_obj hv ha] at obj
  suffices le : k ≤ v.eventKer z B w m e (p.D b n + q.D b n) by
    change (((v.slot z B w).gen.obj _).quot (v.eventKer z B w m e (p.D b n + q.D b n))).rk ≤ _
    rw [Ob.rk_quot (facts.lexCut.le m₀), obj]
    exact (sub_le_sub_left (OAI.NumberTheory.HeckeWeil.AR.len_mono le) _).trans hklen
  obtain ⟨A, hA, -, ale⟩ := Pen.dp_cofinal y _ ha.width
  obtain ⟨C, hC, -, cle⟩ := Pen.dp_cofinal z _ hc.width
  change A.DP y at hA
  change C.DP z at hC
  refine detectSplit facts.lex facts.lexCut m₀ (facts.mem hA.toPD hc.toPD)
    (facts.mem hA.toPD hC.toPD) ale cle (by rwa [obj]) ?_
  intro s hs t ht
  rw [facts.map ha.toPD hc.toPD hA.toPD hC.toPD hs ht, facts.grid hA hC]
  have left := (v.vertical B w).gen.map_on (p.D b n) A s
  rw [vertical_obj hv ha, vertical_obj hv hA.wallPD] at left
  have right : W.η.arr (W.mark T (q.D b n) C t) :ₒ
      W.η.ob (W.horiz T.E (q.D b n)) ⟶ W.η.ob (W.horiz T.E C) :=
    ⟨by rw [W.η.src_arr, W.src_mark], by rw [W.η.tgt_arr, W.tgt_mark]⟩
  have law := (LoomTheory.law T.E h hv.full good (fun _ => room.color) hA hC valid signed).generic B w
  refine law.le_event (Finset.Subset.refl _) track.event ?_ ?_
  · change _ ≤ (W.η.ob (v.q.S A B w * W.horiz T.E C)).full
    rw [W.η.ob_mul (W.η.dom_all _) (W.η.dom_all _)]
    change _ ≤ (v.q.gS A B w * W.η.ob (W.horiz T.E C)).full
    rw [← (left.mul right).tgt]
    exact Arr.map_le_full ..
  intro g hg
  let label := g.g p.i + p.sign • g.g p.j
  have hy := pair_y hv B w p ha hA hs (g.g p.i) (g.g p.j)
    (hg.1.y _ track.mem₁) (hg.1.y _ track.mem₂) (cover g hg).1
  have hz := pair_z (W := W) q hq hb hr hrn hC cle ht (g.g p.i) (g.g p.j)
    (hg.1.z _ track.mem₁) (hg.1.z _ track.mem₂) (cover g hg).2
  rw [track.sign] at hz
  exact (Arr.map_mono _ (hall label)).trans ((env.map_cross left right label).trans
    ((Ob.cross_mono _ _ hy hz).trans (cross_rect v w track A C g)))

end OAI.NumberTheory.BSD.RADCOM.SecondDiff
