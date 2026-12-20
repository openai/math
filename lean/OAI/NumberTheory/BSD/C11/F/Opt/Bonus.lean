module

public import OAI.NumberTheory.BSD.Cat.Form.ChartBase
import OAI.NumberTheory.BSD.C09.Chart.PaletteAPI
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD

namespace Degree

variable {L : Type*} [RankLat L] (D : Degree L)

/-- Add overlap with a cut, weighted (truncated below at zero). -/
def bonus (s : ℝ) (K : L) : Degree L :=
  D.addRegular (fun x => max s 0 * len (x ⊓ K))
    (by simp)
    (fun x y => by
      rw [← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
      rw [← len_val, show x ⊓ K ⊓ (y ⊓ K) = x ⊓ y ⊓ K by
        rw [inf_inf_inf_comm, inf_idem]]
      exact add_le_add le_rfl (len_mono (sup_le
        (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl))))
    ⟨max s 0 * total L, fun x =>
      mul_le_mul_of_nonneg_left (len_le_total _) (le_max_right ..)⟩

variable (s : ℝ) (K : L) {x : L}

@[simp] theorem reg_bonus : (D.bonus s K).reg = D.reg := rfl

theorem d_bonus (hx : D.reg x) :
    (D.bonus s K).d x = D.d x + max s 0 * len (x ⊓ K) :=
  D.d_addRegular hx

theorem extd_bonus (x : L) :
    (D.bonus s K).extd x = D.extd x + ↑(max s 0 * len (x ⊓ K)) := by
  by_cases hx : D.reg x
  · rw [extd_eq (D.bonus s K) hx, extd_eq _ hx, d_bonus _ _ _ hx, WithBot.coe_add]
  · rw [extd_not (D.bonus s K) hx, extd_not _ hx, WithBot.bot_add]

@[simp] theorem bonus_zero : D.bonus 0 K = D :=
  extd_ext _ _ fun x => by simp [extd_bonus]

theorem Closed.bonus {D : Degree L} (h : D.Closed) (s : ℝ) (K : L) : (D.bonus s K).Closed :=
  h.addRegular (continuous_const.mul (continuous_len.comp (continuous_id.inf continuous_const)))

end Degree

open ShaFiniteness Stage Obj
variable {G : Stage}

namespace Palette
variable (P : Palette G)

/-- Expand the presentation by a single marked cut. -/
abbrev marked : Palette G where
  Expr := (x : P.Expr) × (P.obj x).Cut
  obj x := P.obj x.1
  pair x y := ⟨P.pair x.1 y.1, P.pairCut x.1 y.1 x.2 y.2⟩
  pairIso x y := P.pairIso x.1 y.1

abbrev mark (x : P.Expr) (K : (P.obj x).Cut) : P.marked.Expr := ⟨x, K⟩

end Palette

namespace Chart
variable [G.Full] {P : Palette G}

private theorem pass (D : Chart P) (s : ℝ) {x y : P.Expr} (f : P.obj x ⟶ₒ P.obj y)
    {K : (P.obj x).Cut} {L : (P.obj y).Cut}
    (h : (D.d (P.pair x y)).extd (P.graph x y f) = (D.d x).extd ⊤)
    (hf : f.map K ≤ L) :
    ((D.d (P.pair x y)).bonus s (P.pairCut x y K L)).extd (P.graph x y f) =
      ((D.d x).bonus s K).extd ⊤ := by
  have e : f.graph ⊓ K.prod L = f.graphOn K := by
    ext ⟨a,b⟩
    rw [Cut.mem_inf, Hom.mem_graph, Cut.mem_prod, Hom.mem_graphOn]
    exact ⟨fun ⟨h₁,h₂,_⟩ => ⟨h₂,h₁⟩, fun ⟨h₂,h₁⟩ =>
      ⟨h₁,h₂,h₁ ▸ (hf (f.map_mem h₂))⟩⟩
  rw [Degree.extd_bonus, Degree.extd_bonus, h, top_inf_eq, Palette.graph, Palette.pairCut,
    ← map_inf, Iso.len_cut, e, Hom.len_graphOn]

private theorem carry (D : Chart P) (s : ℝ) (x y : P.Expr) (e : P.obj x ≅ₒ P.obj y)
    (K L) (he : e.cut K = L) (U)
    (h : (D.d y).extd (e.cut U) = (D.d x).extd U) :
    ((D.d y).bonus s L).extd (e.cut U) = ((D.d x).bonus s K).extd U := by
  rw [Degree.extd_bonus, Degree.extd_bonus, h, ← he, ← map_inf, Iso.len_cut]

omit [G.Full] in
private theorem pack_surj {x y : P.Expr} (p : P.obj (P.pair x y)) :
    ∃ a b, p = P.pack x y a b :=
  ⟨_, _, (P.pack_fst_snd _ _ p).symm⟩

def bonus (D : Chart P) (s : ℝ) : Chart P.marked where
  d x := (D.d x.1).bonus s x.2
  add := by
    rintro ⟨x,K⟩ ⟨y,L⟩ U V
    change ((D.d (P.pair x y)).bonus s (P.pairCut x y K L)).extd (P.pairCut x y U V) =
      ((D.d x).bonus s K).extd U + ((D.d y).bonus s L).extd V
    rw [Degree.extd_bonus, Degree.extd_bonus, Degree.extd_bonus, D.add,
      ← P.pairCut_inf, P.len_pairCut, mul_add, WithBot.coe_add, add_add_add_comm]
  diag := by
    rintro ⟨x,K⟩
    exact pass D s (K := K) (L := K) (P.obj x).id (D.diag x) (by simp)
  swap := by
    rintro ⟨x,K⟩ ⟨y,L⟩ U
    refine carry D s _ _ (P.swapIso x y) (P.pairCut x y K L) (P.pairCut y x L K) ?_ U (D.swap x y U)
    ext p
    obtain ⟨a,b,rfl⟩ := pack_surj p
    simp [Iso.mem_cut, and_comm]
  assoc := by
    rintro ⟨x,K⟩ ⟨y,L⟩ ⟨z,M⟩ U
    refine carry D s _ _ (P.assocIso x y z) (P.pairCut _ _ (P.pairCut x y K L) M)
      (P.pairCut _ _ K (P.pairCut y z L M)) ?_ U (D.assoc x y z U)
    ext p
    obtain ⟨a,q,rfl⟩ := pack_surj p
    obtain ⟨b,c,rfl⟩ := pack_surj q
    simp [Iso.mem_cut, and_assoc]

variable {D : Chart P} {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y}
  {K : (P.obj x).Cut} {L : (P.obj y).Cut}

theorem Integral.bonus (hf : D.Integral x y f) (s : ℝ) (hm : f.map K ≤ L) :
    (D.bonus s).Integral (P.mark x K) (P.mark y L) f :=
  pass D s f hf hm

theorem SatMono.bonus (hf : D.SatMono x y f) (s : ℝ) (hm : f.comap L = K) :
    (D.bonus s).SatMono (P.mark x K) (P.mark y L) f := by
  refine ⟨hf.integral.bonus s ((f.gc ..).mpr hm.ge), hf.injective, ?_⟩
  change ((D.d x).bonus s K).extd ⊤ = ((D.d y).bonus s L).extd f.range
  rw [Degree.extd_bonus, Degree.extd_bonus, top_inf_eq, hf.eq,
      ← Hom.map_comap, hm, Hom.len_map_of_injective hf.injective]

theorem StrictEpi.bonus (hf : D.StrictEpi x y f) (s : ℝ) (hm : f.map K = L) :
    (D.bonus s).StrictEpi (P.mark x K) (P.mark y L) f := by
  refine ⟨hf.integral.bonus s hm.le, hf.surjective, ?_⟩
  change ((D.d x).bonus s K).extd ⊤ =
    ((D.d x).bonus s K).extd f.ker + ((D.d y).bonus s L).extd ⊤
  rw [Degree.extd_bonus, Degree.extd_bonus, Degree.extd_bonus, top_inf_eq,
      top_inf_eq, hf.eq, ← f.rank K, hm, add_comm (len L), inf_comm K,
      mul_add, WithBot.coe_add, add_add_add_comm]

/-! ### Preservation of greatest optimizer by integral maps

Applied to the marked chart. No closedness needed.
-/

variable {a b u : (P.obj x).Cut} {c d v : (P.obj y).Cut} {t : ℝ}

theorem Integral.map_optBetween_le_weakBetween (hf : D.Integral x y f)
    (hu : (D.d x).OptBetween a b t u) (hv : (D.d y).OptBetween c d t v)
    (hac : f.map a ≤ c) (hbd : f.map b ≤ d) :
    f.map u ≤ (D.d y).weakBetween c d t := by
  have h1 := (D.d x).reg_inf hu.reg (hf.reg_comap hv.reg)
  have h2 := (D.d y).reg_sup hv.reg (hf.reg_map hu.reg)
  have hd := hf.diamond u v
  rw [Degree.extd_eq _ hu.reg, Degree.extd_eq _ hv.reg, Degree.extd_eq _ h1,
      Degree.extd_eq _ h2, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at hd
  have hlen := f.len_grade u v
  rw [sup_comm] at hlen
  have lo := hv.lo.trans (le_sup_left (b := f.map u))
  have hi := sup_le hv.hi ((f.map_mono hu.hi).trans hbd)
  have i1 := (D.d x).le_callBetween h1
    (le_inf hu.lo ((f.gc ..).mp (hac.trans hv.lo))) (inf_le_left.trans hu.hi) t
  have i2 := (D.d y).le_callBetween h2 lo hi t
  have ho : (D.d y).OptBetween c d t (v ⊔ f.map u) := by
    refine ⟨h2, lo, hi, ?_⟩
    cash [hu.eqBetween, hv.eqBetween]
  exact le_trans le_sup_right (le_sSup (show _ ∈ {w | (D.d y).OptBetween c d t w} from ho))

theorem Integral.map_weakBetween_le (hf : D.Integral x y f)
    (hv : (D.d y).OptBetween c d t v)
    (hac : f.map a ≤ c) (hbd : f.map b ≤ d) :
    f.map ((D.d x).weakBetween a b t) ≤ (D.d y).weakBetween c d t :=
  (f.gc ..).mpr (sSup_le fun _ hu => (f.gc ..).mp
    (hf.map_optBetween_le_weakBetween hu hv hac hbd))

theorem Integral.preserves_weakBetween {g : P.obj x ⟶ₒ P.obj x}
    (hg : D.Integral x x g) (ha : g.map a ≤ a) (hb : g.map b ≤ b) (t : ℝ) :
    g.map ((D.d x).weakBetween a b t) ≤ (D.d x).weakBetween a b t :=
  (g.gc ..).mpr (sSup_le fun _ hu => (g.gc ..).mp
    (hg.map_optBetween_le_weakBetween hu hu ha hb))

theorem Integral.preserves_weak {g : P.obj x ⟶ₒ P.obj x}
    (hg : D.Integral x x g) (t : ℝ) :
    g.map ((D.d x).weak t) ≤ (D.d x).weak t :=
  hg.preserves_weakBetween (by simp) le_top t

end Chart
end OAI.NumberTheory.BSD
