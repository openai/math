module

public import OAI.NumberTheory.BSD.C02.Landing.Dial
public import OAI.NumberTheory.BSD.C02.Landing.Swallow
public import OAI.NumberTheory.BSD.C02.Landing.Columns
public import OAI.NumberTheory.BSD.C02.Compare.Column
import OAI.NumberTheory.BSD.C02.Compare.PathOps
import OAI.NumberTheory.BSD.C02.Compare.Slim
import OAI.NumberTheory.BSD.C02.Landing.Perform

/-!
# Literal wings as arithmetic rays
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02
open Landing Filter NumberField Graphs
open scoped RankCircuits

variable {B : Bench} {R : Run B} {P : Album B}

namespace Landing.Dial
variable (d : Dial B) {i j k : ℕ}

def glue (e : i+j=k) : Row.Iso (d.row i * d.row j) (d.row k) :=
  fun t => append e (d.D t)

def tumble (e : i+j=k) (e' : j+i=k) : (d.row k).Iso (d.row k) :=
  fun t => swap e e' (d.D t)

def graph (M : Sq B.F j) : Duo B (Twins (d.row j)) :=
  (Duo.graph B _ _ (d.literal M)).reix (tie _)

open scoped Classical in
def plume (M N : Sq B.F j) (t : Time) :
    Matrix (Tail (d.row j) t) (d.row j t) (𝓞 B.F) :=
  Matrix.of (Sum.elim (d.literal M t)
    (Sum.elim (1 : Matrix (d.row j t) (d.row j t) (𝓞 B.F)) (d.literal N t)))

def fork (M N : Sq B.F j) : Duo B (Twins (Twins (d.row j))) :=
  (Duo.graph B _ _ (d.plume M N)).reix (tieFour _)

variable {M N : Sq B.F j} {b : ℝ}

theorem graph_play (hc : P.Close) (hm : Growth M b) :
    P.plays (d.graph M) (d.σ * b / 2) := by
  rw [graph, div_eq_mul_one_div]
  apply hc.reix
  apply hc.graph (d.slim j) (d.slim j) _ (mul_nonneg d.pos.le hm.1) (by norm_num)
  · filter_upwards with t
    rw [div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  · exact fun _ => d.arch hm

theorem fork_play (hc : P.Close) (hm : Growth M b) (hn : Growth N b) :
    P.plays (d.fork M N) (d.σ * b / 4) := by
  have hb := mul_nonneg d.pos.le hm.1
  have hs := d.slim j
  rw [fork, div_eq_mul_one_div]
  apply hc.reix
  apply hc.graph hs (hs.sum (hs.sum hs)) _ hb (by norm_num)
  · exact Eventually.of_forall fun t => (WOps.tail_ratio _ t).le
  · classical
    intro ε hε
    filter_upwards [d.arch hm hε, d.arch hn hε] with t h g f a c
    rcases a with a|(a|a)
    · exact h f a c
    · change ‖f ((1 : Matrix (d.row j t) (d.row j t) (𝓞 B.F)) a c)‖ ≤ _
      have he := Real.one_le_exp (mul_nonneg (add_nonneg hb hε.le) (B.rate_pos t).le)
      rw [Matrix.one_apply]
      split
      · simpa using he
      · simpa using zero_le_one.trans he
    · exact g f a c

theorem graph_any (hc : P.Close) (M : Sq B.F j) :
    ∃ c, P.plays (d.graph M) c := by
  obtain ⟨_,h⟩ := M.growth
  exact ⟨_, d.graph_play hc h⟩

private theorem grow {b' : ℝ} (hm : Growth M b) (le : b ≤ b') :
    Growth M b' := by
  refine ⟨hm.1.trans le, fun ε hε => ?_⟩
  filter_upwards [hm.2 ε hε] with _ h f a c
  exact (h f a c).trans (by gcongr)

theorem fork_any (hc : P.Close) (M N : Sq B.F j) :
    ∃ c, P.plays (d.fork M N) c := by
  obtain ⟨a,ha⟩ := M.growth
  obtain ⟨b,hb⟩ := N.growth
  exact ⟨_, d.fork_play hc (grow ha (le_max_left a b)) (grow hb (le_max_right ..))⟩

end Landing.Dial

namespace Trial
variable {v : B.V} {l : Gear} {I : Type 1} {D : Catalog Arena2}
variable (T : Trial R v l I) (c : Coda T.cv D)

private theorem path_wing [ColumnAPI] {A E S : Row Time}
    (M : (t : Time) → Matrix (E t) (A t) (𝓞 B.F))
    (e : Row.Iso (A+E) S) {s : ℝ} (hs : 0 ≤ s) :
    T.path c ((Duo.graph B A E M).reix e) s =
      c.W.perm (RowWeb.pullIso T.time e) (c.W.wing 1 (T.embed M) s) := by
  let b := Gamut.graph B M
  have h : b.Tame := Gamut.graph_tame ..
  change T.path c ((Duo.columns B b).reix e) s = _
  have hp : s • T.notes b h = liftPitch (A ∘ T.time) (E ∘ T.time) s := by
    ext i j; cases j
    · exact mul_one _
    · exact mul_zero _
  rw [path_reix T c (ColumnAPI.realized R b h), path_columns T c b h hs,
    columns_graph, hp]
  rfl

variable (d : Dial B) {i j k : ℕ}

abbrev script (M : Sq B.F j) :
    Mat T.cv.toAtmos (d.row j ∘ T.time) (d.row j ∘ T.time) :=
  T.embed (d.literal M)

theorem integral_script (M : Sq B.F j) : (T.script d M).Integral :=
  T.integral_embed _

theorem script_val (M : Sq B.F j) (p : I) :
    T.script d M p = (M (d.D (T.time p))).map (B.emb v) := rfl

theorem path_swallow [ColumnAPI] (M : Sq B.F j) {s : ℝ} (hs : 0 ≤ s) :
    T.path c (d.graph M) s = c.W.swallow 1 (T.script d M) s := by
  rw [Dial.graph, T.path_wing c _ _ hs, WOps.swallow]
  rw [show RowWeb.pullIso T.time (tie (d.row j)) = tie (d.row j ∘ T.time) from
    funext fun _ => Equiv.ext fun _ => rfl]

private theorem embed_plume (M N : Sq B.F j) :
    T.embed (d.plume M N) = tail (T.script d M) (T.script d N) := by
  classical
  ext p x y
  rcases x with x|(x|x)
  · rfl
  · change d.row j (T.time p) at x y
    change B.intEmb v ((1 : Matrix (d.row j (T.time p)) (d.row j (T.time p))
      (𝓞 B.F)) x y) = (1 : Matrix _ _ (B.K v)) x y
    rw [Matrix.one_apply, Matrix.one_apply]
    split
    · exact map_one _
    · exact map_zero _
  · rfl

theorem path_forked [ColumnAPI] (M N : Sq B.F j) {s : ℝ} (hs : 0 ≤ s) :
    T.path c (d.fork M N) s = c.W.forked 1 (T.script d M) (T.script d N) s := by
  rw [Dial.fork, T.path_wing c _ _ hs, T.embed_plume, WOps.forked,
    show RowWeb.pullIso T.time (tieFour (d.row j)) = tieFour (d.row j ∘ T.time) from
      funext fun _ => Equiv.ext (by rintro (_|(_|(_|_))) <;> rfl)]

variable {M N P : Sq B.F j}

theorem script_mul (h : ∀ D, N D = P D * M D) :
    T.script d N = T.script d P * T.script d M := by
  apply Mat.ext
  intro p
  rw [Mat.mul_apply, script_val, script_val, script_val, h, Matrix.map_mul]
  rfl

theorem script_add (h : ∀ D, M D + N D = P D + P D) :
    T.script d M + T.script d N = T.script d P + T.script d P := by
  apply Mat.ext
  intro p
  have hx := congrArg (fun m => Matrix.map m (B.emb v)) (h (d.D (T.time p)))
  rw [Matrix.map_add, Matrix.map_add] at hx
  · exact hx
  · exact map_add _
  · exact map_add _

theorem script_swap {e : i+j=k} {e' : j+i=k} {M : Sq B.F k}
    (h : IsSwap e e' M) :
    T.script d M = Mat.perm _ (RowWeb.pullIso T.time (d.tumble e e')) := by
  ext p x y
  erw [script_val, Matrix.map_apply, Mat.perm_apply, h]
  split_ifs with h₁ h₂ h₂
  · exact map_one _
  · exact (h₂ h₁.symm).elim
  · exact (h₁ h₂.symm).elim
  · exact map_zero _

theorem script_cyl {e : i+j=k} {M : Sq B.F i} {N : Sq B.F k} (h : IsCyl e M N) :
    ∀ p x y, (T.script d M).kron (1 : Mat _ (d.row j ∘ T.time) (d.row j ∘ T.time)) p x y =
      T.script d N p (d.glue e (T.time p) x) (d.glue e (T.time p) y) := by
  have aux D (x y : Idx i D) (r s : Idx j D) :
      N D (append e D (x,r)) (append e D (y,s)) = M D x y * (if r = s then 1 else 0) := by
    rw [h, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rintro p ⟨x,r⟩ ⟨y,s⟩
  classical
  let t := d.D (T.time p)
  rw [Mat.kron_apply, Matrix.kroneckerMap_apply, Mat.one_apply, Matrix.one_apply]
  change B.emb v (M t x y) * _ =
    B.emb v (N t (append e t (x,r)) (append e t (y,s)))
  erw [aux, map_mul]
  congr 1
  split_ifs with h₁ h₂ h₂
  · exact (map_one _).symm
  · exact (h₂ h₁).elim
  · exact (h₁ h₂).elim
  · exact (map_zero _).symm

theorem script_depth {M : Sq B.F 0} {t : ℝ} (h : M.Deeper v t) :
    (T.script d M).Weigh (-((l : ℝ) * (d.σ * t))) := by
  intro w hw
  filter_upwards [T.tendsto_time.eventually (d.depth h)] with p hp x y
  set z := T.script d M p x y
  by_cases hz : z = 0
  · simp [hz]
  rw [HeckeWeil.T.Tariff.scalar_of_ne _ hz, abv_eq, WithBot.coe_le_coe]
  refine le_trans ?_ hw.le
  have hle : Real.log ‖z‖ ≤ -(d.σ*t*B.rate (T.time p)) :=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr (hp x y)
  apply (mul_le_mul_of_nonneg_left hle (T.cv.tariff p).pos.le).trans
  change ((l : ℝ) / B.rate (T.time p)) * _ ≤ _
  rw [mul_neg, mul_comm (d.σ*t), ← mul_assoc, div_mul_cancel₀ _ (B.rate_pos _).ne']

end Trial
end OAI.NumberTheory.BSD.C02
