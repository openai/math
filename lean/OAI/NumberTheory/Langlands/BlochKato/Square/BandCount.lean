module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Book
public import OAI.NumberTheory.Langlands.BlochKato.Square.Interaction.InteractionCount
public import OAI.NumberTheory.Langlands.BlochKato.Square.ProbeCover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Matching layers on seam representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands Langlands

open Section Langlands.ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]

variable {p q : ℝ}

private theorem net_cover (S₀ : Strip G) (p₀ : 0 < p) {c : Cut S} {f : MP G ι → Cut S}
    (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (full : ∀ a, p ≤ a.mass → f a = c) :
    ProbeCover ⌈p/S₀.mass⌉₊ c (fun i => f (.single i S₀.profile)) := by
  classical
  let a (i : ι) : MP G ι := .single i S₀.profile
  have k (s : Finset ι) (hs : s.Nonempty) : s.sup (fun i => f (a i)) = f (∑ i ∈ s, a i) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton => simp
    | cons i s hi _ ih =>
      have z : (∑ j ∈ s, a j) i = 0 := by
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero (fun j hj => Finsupp.single_eq_of_ne
          (fun h => hi (h.symm ▸ hj)))
      rw [Finset.sup_cons, ih, Finset.sum_cons, add_comm, epoch_add_sup _ z, sup, sup_comm]
  intro s e
  have mp := S₀.mass_pos
  rw [k s (Finset.card_pos.mp (e.symm ▸ Nat.ceil_pos.mpr (div_pos p₀ mp)))]
  apply full
  simpa [MP.mass_sum,a,e] using (div_le_iff₀ mp).mp (Nat.le_ceil (p/S₀.mass))

private def net (hp : P.w = fun _ => p) (p₀ : 0 < p) (s : Strip G) :
    ProbeNet ι ⌈p/s.mass⌉₊ (P.box A).lo (P.box A).hi where
  row i := P.slot A false (.single i s.profile)
  point i j := P.panel A true (.single j s.profile) (.single i s.profile)
  cover := net_cover s p₀ (P.slot_sup bs _) (fun _ h => P.slot_full bs (by rwa [hp]))
  parts i := net_cover s p₀ (f:=fun U => P.panel A true U (.single i s.profile))
    (fun _ _ => P.panel_sup bs ..)
    (fun _ h => by rw [P.panel_eq bs,P.slot_full bs (by rwa [hp])]
                   exact inf_eq_right.mpr (P.has_slot bs ..).2)
  le_hi := (P.box A).le
  le_row _ := (P.has_slot bs ..).1
  le_point _ _ := (P.has_panel bs ..).1


namespace Couple

variable (coup : Couple P Q)
variable {n : ℕ} {x s t : ℕ → Fronds A}
variable (apart_st : ∀ k l, Apart (s k) (t l))

private def rate (t : ℕ → Fronds A) (m : ℕ) (k : ℕ) :=
  (Q.box A).hi.gap (ev (t k) coup.right) / (m:ℝ)^2

private def grid (apart_st : ∀ k l, Apart (s k) (t l)) {w : Cut S}
    (hw : ∀ k, k < n → w ≤ coup.shell (s k) (t k)) (m : ℕ) (j) :
    GridCount n (band A P Q j) w (P.box A).lo
      (fun k => ev (s k) coup.left) (coup.rate t m) where
  row a := (P.box A).Has a ∧ ∀ k, Apart (Q,ev (t k) coup.right) a
  floor_row := ⟨Ivl.has_lo _,fun _ =>
    ((coup.apart.prod (coup.flip.apart_ev _).symm).symm.boxP bs).loK⟩
  s_row k := ⟨ev_has .., fun l => ((coup.apart_ev (s k)).prod
    (ev_ev_apart (apart_st k l) coup.apart _ _)).symm⟩
  floor_le _ := (ev_has ..).1
  sup h k := ⟨h.1.sup k.1,fun l => (h.2 l).supK (k.2 l)⟩
  inf h k := ⟨h.1.inf k.1,fun l => (h.2 l).infK (k.2 l)⟩
  nn _ := div_nonneg (Cut.gap_nonneg ..) (sq_nonneg _)
  cyl := (P.box A).cyl (Q.box A)
  cyl_mono := fun _ _ h => Ivl.cyl_mono _ _ h
  veil k a := (P.box A).corect (Q.box A) a (ev (t k) coup.right)
  veil_mono _ _ _ h := Ivl.corect_mono _ _ h le_rfl
  veil_ge k _ h := by
    rw [Ivl.corect_eq h.1 (ev_has ..)]
    exact le_sup_left
  veil_z := hw

private def ceiling (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [SecondCountableTopology G] (q : ℝ) (j : ZIdx) : ℕ :=
  ⌈q/((lens G).big j).mass⌉₊

private theorem ceiling_pos (q₀ : 0 < q) (j) : 0 < ceiling G q j :=
  Nat.ceil_pos.mpr (div_pos q₀ (Strip.mass_pos _))

variable (p₀ : 0 < p) (q₀ : 0 < q) (hp : P.w = fun _ => p) (hq : Q.w = fun _ => q)
include p₀ q₀ hp hq

private theorem grid_joins {w : Cut S} (hw : ∀ k, k < n → w ≤ coup.shell (s k) (t k)) (j) :
    Joins (P.box A).lo (coup.grid apart_st hw (ceiling G q j) j).Hit (P.box A).hi := by
  refine (net (A:=A) hp p₀ ((lens G).tiny j)).matched
    (net (A:=A) hq q₀ ((lens G).big j)) (ceiling_pos q₀ j)
    (fun k : Fin n => ev (t k) coup.right) (fun i e k => ?_)
  let y := (net (A:=A) hq q₀ ((lens G).big j)).point i e
  have d (l) : Apart (Q,ev (t l) coup.right) P :=
    (coup.apart.prod (coup.flip.apart_ev _).symm).symm
  have hy : (Q.box A).Has y := Q.has_panel bs ..
  refine ⟨⟨P.has_panel bs ..,fun l => (d l).panel ..⟩,
    fun a => (P.box A).rect (Q.box A) a y,fun _ _ h => Ivl.rect_mono _ _ h le_rfl,
    fun _ _ => Ivl.rect_mono _ _ le_rfl hy.2,?_,?_⟩
  · dsimp only
    rw [band_comm,Ivl.rect_comm]
    simp only [y,net]
    rw [P.panel_comm,Q.panel_comm]
    exact rect_le_band bs coup.apart.symm j i e ((lens G).test _) ((lens G).test _)
  · intro l hl u v hu hv
    have f := ((d l).boxP (A:=A) bs).prod ((hu.2 l).prod (hv.2 l))
    have f' : Apart ((Q.box A), y, ev (t l) coup.right) ((P.box A), u, v) := by
      have g := f.symm.fst
      exact ((g.boxP bs).prod ((g.panel ..).prod f.symm.snd)).symm
    exact le_trans (mul_le_mul_of_nonneg_left (k ⟨l,hl⟩) (Cut.gap_nonneg ..))
      (Ivl.gap_rect_corect hu.1 hy hv.1 (ev_has ..) (Q.bare_box _) f').symm.le

include apart_st

private theorem grid_count {w : Cut S} (hw : ∀ k, k < n → w ≤ coup.shell (s k) (t k))
    (hx : ∀ k i, i < k → s i ≤ x k) (j) :
    ∑ k ∈ Finset.range n, (rk (s k P.w) - rk (x k P.w)) * rk (t k Q.w) ≤
      (band A P Q j).gap w * (ceiling G q j : ℝ)^2 := by
  have g := GridCount.count _ (grid_joins (coup:=coup) apart_st p₀ q₀ hp hq hw j)
    (x:=fun k => ev (x k) coup.left) (fun k i h => (ev_le ..).mpr (hx k i h _))
  rw [← div_le_iff₀ (sq_pos_of_pos (by exact_mod_cast ceiling_pos q₀ j)),Finset.sum_div]
  rw [← ev_bot coup.left] at g
  simp only [rate, ← ev_bot coup.right, gap_ev, Langlands.gap, Pi.bot_apply, inf_bot_eq,
    rk_bot, sub_zero] at g
  simpa only [mul_div_assoc] using g

open _root_.Filter Topology

omit p₀ hp hq apart_st in
private theorem ceiling_lim : Tendsto (fun j => ceiling G q j * zMass j) thinU.f (𝓝 q) := by
  let m j := ((lens G).big j).mass
  have k : Tendsto (fun j => (q / m j) * zMass j) thinU.f (𝓝 q) := by
    convert (tendsto_const_nhds (x:=q)).div (lens G).big_lim one_ne_zero using 1
    · ext; dsimp only [m,Pi.div_apply]; rw [div_div_eq_mul_div]; ring
    · rw [div_one]
  have u : Tendsto (fun j => q / m j * zMass j + zMass j) thinU.f (𝓝 q) := by
    simpa only [add_zero] using k.add tendsto_zMass
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le k u
  · exact fun j => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zMass_pos j).le
  intro j; dsimp only [ceiling,m]
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos q₀ (Strip.mass_pos _)).le).le
    (zMass_pos j).le

omit p₀ q₀ hp hq apart_st in
private theorem rep_clip {z : Fronds A} (h : ∀ k, coup.Dance (s k) (t k) z) (n : ℕ) :
    ∃ w, (coup.sew z).ZRep w ∧ ∀ j k, k < n → w j ≤ coup.shell (s k) (t k) := by
  induction n with
  | zero => exact (coup.sew z).exists_zRep.imp (fun _ r => ⟨r,by simp⟩)
  | succ n ih =>
    obtain ⟨w,r,a⟩ := ih
    rw [← inf_eq_left.mpr (h n)]
    refine ⟨_,r.inf (Cut.ZRep.std ..), ?_⟩
    intro j k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with d|rfl
    · exact inf_le_left.trans (a _ _ d)
    · exact inf_le_right

theorem count {z : Fronds A} (h : ∀ k, coup.Dance (s k) (t k) z)
    (hx : ∀ k i, i < k → s i ≤ x k) :
    ∑ k ∈ Finset.range n, (rk (s k P.w) - rk (x k P.w)) * rk (t k Q.w) ≤
      rk (z (P.w + Q.w)) * q ^ 2 := by
  obtain ⟨w,r,a⟩ := coup.rep_clip h n
  have k := zRep_hi_delta (A:=A) bs coup.apart
  have u := (ZRank.cls_eq_lead_iff (k.bdd_gap r)).mp ((k.gap r).symm.trans (coup.sew_rank z))
  apply ge_of_tendsto' (u.mul ((ceiling_lim (G:=G) q₀).pow 2))
  intro j
  simp only [mul_pow]
  rw [mul_comm _ (zMass j ^ 2), ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (zMass_pos j).ne')]
  exact grid_count (coup:=coup) apart_st p₀ q₀ hp hq (a j) hx j

end Couple

theorem Book.count (L : Book A) : L.action.Count := by
  intro p q p₀ q₀ n z x s t mx sx apart pass
  obtain ⟨P,Q,hp,hq,c⟩ := couple_exists (G:=G) (ι:=ι) (u:=fun _ => p) (v:=fun _ => q)
    (fun _ => p₀) (fun _ => q₀)
  have e := c.count (n:=n) apart p₀ q₀ hp hq (fun k => pass k hp hq c)
    (fun _ _ h => (sx _).trans (mx h))
  rw [hp,hq] at e
  exact e

end OAI.NumberTheory.Langlands.BlochKato.Square
