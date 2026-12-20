module
public import OAI.NumberTheory.BSD.C06.Marked.Tests
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.C04.Stab.FaceCutGap
import OAI.NumberTheory.BSD.C04.Packet.Slice
import OAI.NumberTheory.BSD.C06.Diagonal.Splice
import OAI.NumberTheory.BSD.C06.Diagonal.Vanish
import OAI.NumberTheory.BSD.Cat.Cyl.CorrLink
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Second diagonal transfer: packet estimate

For a fixed depth on a trailing column, the fixed-depth packets
are ranges of a wall embedding, shifted in width. Thus the same
diagonal cokernel estimate applies to those packets.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Marked

open ShaFiniteness Stage Obj HeckeWeil.AR RankCircuits.EC BSD.C06.Diagonal Scale

namespace Fixed

section

variable {C : Stage} {X Y Z Z' : C.Obj}

lemma corr_weft {D : Stage} (F : AddFun C D) [F.Exact]
    (u : X ⟶ₒ Z) (v : Y ⟶ₒ Z) (trash : Z.Cut) :
    F.corr (.ofCut (weft u v trash)) =
      .ofCut (weft (F.map u) (F.map v) (F.cut trash)) :=
  (F.root_rel_corr _).unique
    (rel_weft (F.root_rel_map u) (F.root_rel_map v) (F.root_rel_cut trash))

lemma loss_le {u : X ⟶ₒ Z} {v : Y ⟶ₒ Z} {trash : Z.Cut}
    {r : Corr X Y} (hr : r = .ofCut (weft u v trash))
    (p : X.Cut) (q : Y.Cut) :
    gap (p ⊓ r.dom) (r.comap q) ≤ gap (u.map p) (trash ⊔ v.map q) := by
  rw [u.gap_map]
  refine (gap_mono_left inf_le_left _).trans (gap_anti_right p ?_)
  subst r
  intro x hx
  obtain ⟨a, ha, b, hb, eq⟩ := Cut.mem_sup.mp (Hom.mem_comap.mp hx)
  obtain ⟨y, hy, rfl⟩ := Hom.mem_map.mp hb
  refine Corr.mem_comap.mpr ⟨y, hy, ?_⟩
  simp only [Corr.cut_ofCut, mem_weft, ← eq, add_sub_cancel_right, ha]

lemma gap_shift (a b : Z.Cut) (i : Z' ⟶ₒ Z) (b' : Z'.Cut)
    (ha : a ≤ i.range) (hb : i.map b' ≤ b) :
    gap a b ≤ gap ⊤ b' := by
  apply (gap_mono_left ha _).trans
  rw [← Hom.map_top, i.gap_map]
  exact gap_anti_right _ ((i.gc _ _).mp hb)

lemma gap_quot (v : Y ⟶ₒ Z) (trash : Z.Cut) :
    gap ⊤ (trash.proj ∘ₒ v).range = gap ⊤ (trash ⊔ v.range) := by
  rw [← Hom.map_top, Hom.comp_map, Hom.map_top, ← trash.range_proj,
    ← Hom.map_top, Hom.gap_map, Hom.comap_map, Cut.ker_proj]

end

section

variable {γ : Type} {C D : Stage} (F : AddFun C D)
  {X : Herm γ ℚ → C.Obj} {W : Herm γ ℚ → D.Obj}
  {op : WallAct WallPos.weight X} {d : WallAct WallPos.weight W}
  {i : GOp W (fun A => F.obj (X A))}
  {T T' : Herm γ ℚ}

lemma map_face [F.RExact]
    (hi : d.Intertwine (op.proj F) i)
    (ht : T' + i.deg = T) (face : Face γ ℚ) :
    (i.run T' T).map (d.faceCut face T') ≤ F.cut (op.faceCut face T) := by
  rw [Hom.gc]
  refine Finset.sup_le fun a ha => ?_
  rw [← Hom.gc, ← GOp.range_comp i _ ht, hi.single a]
  apply (GOp.range_comp_le ..).trans
  rw [WallAct.single_proj, GOp.range_proj]
  exact F.cut_mono (Finset.le_sup (f := fun a => (op.single a (face.thickness a)).range T) ha)

lemma map_den (hi : d.Intertwine (op.proj F) i)
    (ht : T' + i.deg = T) (v B) (hv : B + WallPos.weight v = T) :
    (i.run T' T).map ((d v).range T') = (F.map ((op v).run B T)).map (i.range B) := by
  rw [← GOp.range_comp i _ ht, hi v,
    GOp.range_comp _ i (by rwa [WallAct.deg])]
  rfl

end

variable [RFClosed] {S : ArithSys} {E : Geo} {M : MarkAlg}
  {α : Type} [Finite α] {K : ℝ}

structure Seed (S : ArithSys) (E : Geo) (M : MarkAlg) (α : Type) [Finite α] (K : ℝ) where
  X : PacketSys S E (α ⊕ α)
  hv : X.Valid .full 1 K
  marker : MarkerAct M (split α).inc X.W
  hs : Sound (split α) X marker

namespace Seed

variable (s : Seed S E M α K) (d : Scale) (p : Probe M (whole α))

def lvl : Input M (S.kRF E) α α where
  toWallSys := s.hv.toBase.sys
  act := s.marker
  linear := s.hs.linear
  commutes := s.hs.commutes
  marker_cover := s.hs.cover

def pkt := s.X.slice (d.slice α α)

def raw : Raw (s.pkt d) M (whole α) :=
  d.candidates (.refl _) s.lvl

lemma valid : (s.pkt d).Valid .full (d.σ α) K := by
  have good : (d.slice α α).Good (d.σ α) := by
    rw [← narrow_delta, d.narrow_pd.delta]
    exact Herm.Slice.good_blockInr d.narrow_pd (Herm.isDiag_one.smul _)
  have h := s.hv.slice good
  rw [one_mul] at h
  exact h

abbrev F (S : ArithSys) (E : Geo) (p : Probe M (whole α)) := slotFun S E p.b p.w

abbrev U (A) : ((F S E p).obj (s.lvl.obj A)).Cut :=
  primal s.X A p.b p.w (p.v.pad .inr) p.g p.t.val

abbrev T (B) := d.loft (.refl α) B p.a.wt false

def numerator :=
  ((F S E p).map ((d.num (.refl _) s.lvl p.a).run (d.base α p.A) (T d p p.B))).map
    (s.U p (d.base α p.A))

def denom :=
  (F S E p).cut (d.trash (.refl _) s.lvl (T d p p.B)) ⊔
    ((F S E p).map ((d.den (.refl _) s.lvl p.a.wt).run (d.base α p.B) (T d p p.B))).map
      (s.U p (d.base α p.B))

lemma loss :
    cost (s.pkt d) (s.raw d) (.inr p) ≤ gap (s.numerator d p) (s.denom d p) :=
  loss_le (corr_weft (F S E p) ((d.num (.refl _) s.lvl p.a).run _ _)
    ((d.den (.refl _) s.lvl p.a.wt).run _ _) (d.trash (.refl _) s.lvl (T d p p.B)))
    (s.U p (d.base α p.A)) (s.U p (d.base α p.B))

lemma numerator_le : s.numerator d p ≤ s.U p (T d p p.B) := by
  let J := (d.narrow α + p.a.wt).block p.A
  have ej : d.base α p.A + (s.lvl.act p.a).deg = J := by
    rw [s.lvl.act.deg]
    change (d.narrow α).block p.A + p.a.wt.pad .inl = J
    rw [Herm.pad_inl, Herm.block_add_block, add_zero]
  have hm :
      ((F S E p).map ((s.lvl.act p.a).run (d.base α p.A) J)).map (s.U p (d.base α p.A)) ≤ s.U p J :=
    s.hs.preserved p.a _ J p.b p.w _ p.g p.t.val ⟨_, _, _, _, rfl, rfl, rfl⟩
  rw [numerator, num, GOp.run_mul_right _ _ ej, AddFun.map_comp, Hom.comp_map]
  exact (Hom.map_mono _ hm).trans
    (s.hv.respects _ _ _ p.b p.w (p.v.pad .inr) p.g p.t.val)

def lower (B : Herm α ℚ) := B - p.t.val • p.v.sq ℚ

structure Shift where
  W : WallSys (α ⊕ α) ℚ S.A.G (1 * p.b.m)
  i : GOp W.obj (fun A => (F S E p).obj (s.lvl.obj A))
  deg : i.deg = p.t.val • (p.v.pad .inr).sq ℚ
  intertwine : W.D.Intertwine (s.lvl.D.proj (F S E p)) i
  image : ∀ A, i.range A = s.U p A

lemma shift [PacketSys.Shortening] : Nonempty (s.Shift p) := by
  obtain ⟨W,i,e,_,h,u⟩ := s.hv.short.kerWall rfl p.b p.w (p.allowed.pad (.inr (α := α))) p.g p.t
  exact ⟨W,i,e,h,u⟩

namespace Shift

variable {s p}
variable (h : s.Shift p)

lemma base (B) :
    d.base α (lower p B) + h.i.deg = d.base α B := by
  rw [h.deg, Col.sq_pad, ← Herm.pad_smul]
  change (d.narrow α).block (B - _) + _ = _
  rw [Herm.pad_inr, Herm.block_add_block, add_zero, sub_add_cancel]
  rfl

lemma target :
    T d p (lower p p.B) + h.i.deg = T d p p.B := by
  unfold T loft
  rw [add_right_comm, h.base d]

lemma bound :
    cost (s.pkt d) (s.raw d) (.inr p) ≤
      gap ⊤ (d.gate (.refl α) h.W (lower p p.B) p.a.wt false).range := by
  apply (s.loss d p).trans
  rw [gate, gap_quot]
  apply gap_shift _ _ (h.i.run (T d p (lower p p.B)) _) _
  · rw [← h.i.range_eq (h.target d), h.image]
    exact s.numerator_le d p
  · rw [Hom.map_sup, denom]
    apply sup_le_sup
    · exact map_face _ h.intertwine (h.target d) _
    · rw [← GOp.range_eq _ (by rw [WallAct.deg]; rfl),
        map_den _ h.intertwine (h.target d) _ (d.base α p.B) rfl, h.image]
      exact le_rfl

include h in
lemma empty (hn : ¬(lower p p.B).PD) :
    s.numerator d p = ⊥ := by
  rw [numerator]
  by_cases hp : 0 ≤ p.a.wt
  · have hA : ¬(lower p p.A).PD := by
      intro ha
      apply hn
      rw [lower, ← p.h, add_sub_right_comm]
      exact ha.add_nonneg (Herm.pad_nonneg_iff.mpr hp)
    rw [← h.image, GOp.range_eq _ (h.base d p.A), ← Hom.map_top,
      base_empty h.W d hA, Hom.map_bot, Hom.map_bot]
  · rw [d.num_zero _ _ hp, AddFun.map_zero, Hom.zero_map]

end Shift

lemma packet_loss [FaceCutGap] [PacketSys.Shortening] :
    Normal α (fun t => cost (s.pkt t) (s.raw t) (.inr p)) 0 := by
  obtain ⟨h⟩ := s.shift p
  by_cases hp : (lower p p.B).PD
  · exact (cokernel_small (.refl α) h.W hp p.a.wt false).smaller
      (fun _ => cost_nonneg ..) (fun t => h.bound t)
  · refine Normal.zero fun t => (cost_nonneg ..).antisymm' ((s.loss t p).trans ?_)
    rw [h.empty t hp, gap_of_le bot_le]

lemma normal [FaceCutGap] [PacketSys.Shortening] (t : Test M (whole α)) :
    Normal α (fun d => cost (s.pkt d) (s.raw d) t) 0 := by
  rcases t with t | p
  · exact normal_err (.refl _) s.lvl t
  · exact s.packet_loss p

end Seed

end Fixed

open Filter

public theorem cross [RFClosed] [FaceCutGap] [PacketSys.Shortening] : Cross := by
  constructor
  intro S E M K α _ h ts ε hε
  obtain ⟨X,hv,m,hs⟩ := h
  let s : Fixed.Seed S E M α K := ⟨X,hv,m,hs⟩
  have small : ∀ᶠ d in edge, ∀ t ∈ ts, cost (s.pkt d) (s.raw d) t < ε * d.σ α :=
    (eventually_all_finset _).mpr fun t _ => (s.normal t).small hε
  obtain ⟨d,hd⟩ := small.exists
  exact ⟨_, _, s.raw d, s.valid d, d.σ_cast α, fun t h => (hd t h).le⟩

end OAI.NumberTheory.BSD.C06.Marked
