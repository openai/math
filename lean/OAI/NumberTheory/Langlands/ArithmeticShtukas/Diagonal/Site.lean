module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
public import OAI.NumberTheory.Langlands.WireSys.ULExist
public import OAI.NumberTheory.Langlands.PP.Mark
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.WinProfile

/-!
# Normalized windows at a low cloud
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open Ranked WireSys Filter
open scoped Ac Topology

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
    {M : PackOn B K} {P : WireSys K}

namespace Site

open CategoryTheory.Langlands

variable (s : Site M P) {d : ℝ} (hd : 0 < d) {X : K}

abbrev tag : Sb (win (s.scale*d) (s.V X)) → (s.sys hd).pred X := id

theorem sys_mass (X) : (s.sys hd).mass X = P.mass X := by
  have h := mul_pos s.pos hd
  change (Low.port s.V h).sys.mass X = _
  rw [(s.lamp.amp h).base.mass_eq, Porthole.mass_eq]
  exact (s.lamp.raw.R.port_rank h (s.lamp.F X)).trans (s.mass X)

theorem rk_tag (p) :
    rk (s.tag hd (X := X) p) = rk p / (s.scale*d) := rfl

theorem dist_tag (p q) :
    dist (s.tag hd (X := X) p) (s.tag hd q) = dist p q / (s.scale*d) := by
  change rdist _ _ = rdist _ _ / _
  rw [rdist_eq, rdist_eq, sub_div]
  rfl

theorem dif_eq (p q : P.pred X) :
    s.dif d p q =
      dist (s.tag hd (s.view d p)) (s.tag hd (s.view d q)) * d := by
  rw [dist_tag, dif, ← div_div, div_mul_cancel₀ _ hd.ne']

open Depths

def marker (t : ℝ) : (s.sys hd).toPP.Mark where
  val _ := s.tag hd (D (s.scale*t) _)
  stable _ := push_D_le _ _

theorem marker_anti : Antitone (s.marker hd) :=
  fun _ _ h _ => D_anti (mul_le_mul_of_nonneg_left h s.pos.le) _

omit [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] in
private theorem D_tensor {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LocalCore C] [SemTensor C] [TailTensor C] (X Y : C) (t : ℝ) :
    (D t X).tensor (⊤ : Sb Y) = D t (X ⊗ₒ Y) := by
  rw [← TauDepth.tau_range, ← TauDepth.tau_range, tau_tensor_right, Mor.range_tensor]
  simp

theorem cyl_marker (t : ℝ) (X Y) :
    (s.sys hd).ten.cyl Y (s.marker hd t X) = s.marker hd t (X ⊗ₒ Y) := by
  let e := (Low.eval s.V (s.scale*d)).mul X Y
  change e.hom.push ((D (s.scale*t) _).tensor ⊤) = _
  rw [D_tensor, push_D _ e.hom_epic]
  rfl

theorem rk_marker (t : ℝ) (X) :
    d * rk (s.marker hd t X) = max (d - max t 0) 0 * (s.sys hd).mass X := by
  have h := mul_pos s.pos hd
  have em : (s.sys hd).mass X = Low.rank s.V X :=
    (Porthole.mass_eq _ X).trans (Low.port_rank s.V h X)
  have el : len _ (win (s.scale*d) (s.V X)) = s.scale*d * Low.rank s.V X := by
    simpa only [max_eq_left h.le] using! Low.len_eval s.V (s.scale*d) X
  change d * ((len _).sb (D _ (win _ (s.V X))) / (s.scale*d)) = _
  rw [Length.sb_D, Length.h_win, el, em, ← mul_min_of_nonneg _ _ s.pos.le]
  have hh : d - max (min t d) 0 = max (d - max t 0) 0 := by grind
  have he := mul_max_of_nonneg (min t d) 0 s.pos.le
  rw [mul_zero] at he
  rw [← he, ← hh, Low.rank]
  field_simp [s.pos.ne']

theorem val_eq {V : K → Type} {I : Type}
    (t : PPTrial V I X) (p : ∀ {Y}, V Y → P.pred Y) (a : I → ℝ) :
    s.val d t p a =
      d * rk (t.read (fun i => s.tag hd (s.view d (p i))) (fun k => s.marker hd (a k) _)) := by
  unfold val
  simp only [TauDepth.tau_range]
  change _ = d * (_ / (s.scale*d))
  rw [← div_div, mul_div_cancel₀ _ hd.ne']
  rfl

end Site

namespace Breeze

variable (b : Breeze M P) {d : ℝ}

theorem exists_ul [RankQuotients.{0}] (hd : 0 < d) :
    ∃ T, Nonempty (UL b.U (fun i => (b.site i).sys hd) T) :=
  Bdd.exists_ul (fun X => ⟨P.mass X, .of_forall fun i => ((b.site i).sys_mass hd X).le⟩)

theorem dif_eq {hd : 0 < d} {T} (u : UL b.U (fun i => (b.site i).sys hd) T)
    {X} (p q : P.pred X) :
    b.dif d p q =
      dist (u.cls (fun i => (b.site i).view d p))
        (u.cls (fun i => (b.site i).view d q)) * d := by
  apply Tendsto.limUnder_eq
  exact ((u.tendsto_dist _ _).mul_const d).congr (fun i => ((b.site i).dif_eq hd p q).symm)

end Breeze

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
