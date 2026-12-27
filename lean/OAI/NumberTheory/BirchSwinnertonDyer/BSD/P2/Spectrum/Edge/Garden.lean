module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Mirror

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {D : Market Op d}

open Ops Space Layer
variable {X : Space M D} {Y : Layer X}

variable {P : Shifts d} {p : Test P} {S : Finset P.Letter}
  {J K q n : ℕ} {τ η ε : ℝ}
variable {W : Window d} {T : Tiles p W η} {w : Pattern T ε n}

/-!
# Geometry and survival of the transfers
-/

/-- A row per input tile, confined to a miniaturized cell. -/
structure Garden (X : Space M D) (w : Pattern T ε n) where
  label : T.I → M.Row
  seeds : Seeded X.start (fun _ => mainPage) label w.cell 0

namespace Garden

variable (G : Garden X w)

def x (i : T.I) : X.A := X.row (G.label i)
def y (i) (j : d) := mirror T.θ j (G.x i)

lemma aug (i) : X.aug (G.x i) = 0 := aug_row _

lemma bud (i) : w.Bud i (G.x i) :=
  ⟨G.aug i,G.seeds.loc i⟩

lemma link (i j) : Link (G.x i) (G.y i j) :=
  ((G.bud i).patch.mirror (G.aug i) j).2

/-- Input: take powers up to original size, sum within an input band. -/
def input (s : Fin p.n) : X.A :=
  ∑ i ∈ Finset.univ.filter (fun i => T.src i = s), G.x i ^ zoom n

variable [Nonempty d]

def stem (j : Option d) (i : T.I) : X.A :=
  G.x i ^ (w.exps j i).1 * G.y i (lane j) ^ (w.exps j i).2

/-- Transfer: each tile's contribution is a tagged mirror. -/
def t (j : Option d) : X.A :=
  ∑ i, G.stem j i

theorem t_aug (j : Option d) : X.aug (G.t j) = 0 := by
  simp [t,stem,G.aug, (w.exps_pos _ _).1.ne']

theorem tag (j i) : w.Tag j i (G.stem j i) :=
  w.tagged (G.bud i) ((G.bud i).patch.mirror (G.aug i) _).1

def platform : Platform X p η n where
  w := W
  frame := lens ε
  t := G.t
  input := G.input
  t_aug := G.t_aug
  t_frame j k := conf_sum (fun i _ => w.tag_bound (G.tag j i) k)
  input_conf s k := by
    apply conf_sum
    intro i hi
    obtain ⟨_,rfl⟩ := Finset.mem_filter.mp hi
    exact (G.bud i).power_conf k

variable {G} {c : ℝ}

theorem stem_v (j i) (hx : Y.V c (G.x i) 0) : Y.V c (G.stem j i) 0 :=
  (hx.pow_zero _).mul_zero (((G.link _ _).go.v hx).pow_zero _)

theorem position (hc : 1 ≤ c) (hv : ∀ i, Y.V c (G.x i) 0) :
    Position G.platform Y c :=
  ⟨hc,fun j => v_sum (fun i _ => stem_v j i (hv i)),
    fun _ => v_sum (fun i _ => (hv i).pow_zero _)⟩

/-! ## Survival -/

omit [Nonempty d] in
theorem input_detects (i)
    (hh : Y.High c (G.input (T.src i))) : Y.High c (G.x i) := by
  have hz : 0 < zoom n := Nat.cast_pos.mp w.zp
  apply high_root hz
  refine ((G.bud i).power_rad).isolate (f := fun i => G.x i ^ zoom n) (by simp) ?_ ?_ hh
  · exact fun j _ => by simp [G.aug, hz.ne']
  intro j hj h
  rcases T.pair j i h (Finset.mem_filter.mp hj).2 with he|he
  · exact .inl (((G.bud j).power_rad).below.mono he)
  · exact .inr (((G.bud j).power_rad).above.mono (neg_le_neg he))

variable (G)

def roots : Set X.A := {z | (∃ i, G.x i = z) ∨ ∃ i j, G.y i j = z}

/-- Nonunital algebra of the initials and mirrors. -/
def gardenAlg := NonUnitalAlgebra.adjoin ℚ G.roots

omit [Nonempty d] in section

private lemma root_pow {r : X.A} (hr : r ∈ G.roots) {m : ℕ} (hp : 0 < m) :
    r ^ m ∈ G.gardenAlg := by
  have hm : r ∈ G.gardenAlg := NonUnitalAlgebra.subset_adjoin ℚ hr
  induction m, hp using Nat.le_induction with
  | base => simpa
  | succ m _ ih => rw [pow_succ]; exact mul_mem ih hm

lemma input_mem (s) : G.input s ∈ G.gardenAlg :=
  sum_mem (fun i _ => G.root_pow (.inl ⟨i,rfl⟩) (Nat.cast_pos.mp w.zp))

end

lemma t_mem (j) : G.t j ∈ G.gardenAlg :=
  sum_mem (fun i _ => mul_mem
    (G.root_pow (.inl ⟨i,rfl⟩) (w.exps_pos j i).1)
    (G.root_pow (.inr ⟨i,_,rfl⟩) (w.exps_pos j i).2))

/-- Multipliers preserving nonvanishing modulo positive order. -/
def preserving (Y : Layer X) (c : ℝ) : Submonoid X.A where
  carrier := {u | ∀ z ∈ G.gardenAlg, u*z ∈ G.gardenAlg ∧ (Y.High c (u*z) → Y.High c z)}
  one_mem' := by simp
  mul_mem' := by
    rintro u v hu hv z hz
    rw [mul_assoc]
    obtain ⟨a,b⟩ := hv _ hz
    exact ⟨(hu _ a).1, fun h => b ((hu _ a).2 h)⟩

section

variable (ha : ∀ i j, Aligned Y c (G.x i) (G.y i j))
include ha

lemma roots_firm : ∀ z ∈ G.roots, Y.Firm c z := by
  rintro _ (⟨i,rfl⟩|⟨i,j,rfl⟩)
  · exact (ha i (Classical.arbitrary d)).left
  · exact (ha i j).right

lemma preserve (o) : G.t o ∈ G.preserving Y c := by
  intro z hz
  refine ⟨mul_mem (G.t_mem o) hz,fun hk => ?_⟩
  rw [mul_comm] at hk
  have hf := adjoin_firm (G.roots_firm ha) hz
  have ht := w.kill_tagged (G.tag o)
    (fun i => stem_v _ _ (ha i (lane o)).left.v) hf hk
  have hx i := (ha i (lane o)).kill_product hf
    (w.exps_pos o i).1 (w.exps_pos o i).2 (ht i)
  apply kill_all (G.roots_firm ha) hz
  rintro _ (⟨i,rfl⟩|⟨i,j,rfl⟩)
  · exact hx i
  · exact ((ha i j).kill hf).mp (hx i)

theorem survival (hs : ∃ i, ¬ Y.High c (G.x i)) (J : ℕ) :
    ∃ s, ∀ k : ℕ, ¬ Y.High c (G.platform.den J ^ k * G.input s) := by
  obtain ⟨i,hi⟩ := hs
  refine ⟨T.src i,fun k hh => hi (input_detects i ?_)⟩
  have mem : G.platform.den J ^ k ∈ G.preserving Y c :=
    pow_mem (prod_mem (fun j _ => pow_mem (G.preserve ha j) _)) _
  exact (mem _ (G.input_mem _)).2 hh

end

theorem light_survival :
    Light (fun Y => ∀ c, 1 ≤ c → (∀ i, Y.V c (G.x i) 0) → (∃ i, ¬ Y.High c (G.x i)) →
      ∃ s, ∀ k : ℕ, ¬ Y.High c (G.platform.den J ^ k * G.input s)) :=
  (light_all (fun i => light_all (fun j =>
    (G.link i j).align (G.aug i) (mirror_aug (G.aug i))))).imp
      (fun _ h c hc hv hs => G.survival (fun i j => h i j c hc (hv i)) hs J)

/-! ## Promotion for adjunction -/

variable {M' : Arena Op} {L : Lift M M'} {X' : Space M' D}

def next (m : Promotion X.start L X') : Garden X' w :=
  ⟨_,G.seeds.promote m⟩

lemma next_t (m : Promotion X.start L X') :
    (G.next m).platform.t = m.map ∘ G.t := by
  funext o
  simp [platform,t,stem,y,mirror,turn,x,next,row]

end Garden

section

open Adjunction

lemma Pattern.cap (w : Pattern T ε n) (a : ℝ) :
    ∃ K, ∀ i z, z ∈ region a (w.cell i) → z.1 ≤ K := by
  obtain ⟨b,hb⟩ := (Set.finite_range
    (fun i => topRad (T.tile i).toBand / zoom n)).bddAbove
  exact ⟨b,fun i _ hz => (mini_rad w.zp hz).trans (hb (Set.mem_range_self i))⟩

lemma plant [Nonempty d] [Nontrivial Op] (w : Pattern T ε n) (D : Market Op d)
    (Z : Set (Ink Op (Option d))) (h : Listable Z) :
    ∃ (M : Arena Op) (X : Space M D) (G : Garden X w),
      Nonempty (Kit Z G.platform.t) := by
  obtain ⟨_,hb⟩ := w.cap D.a
  obtain ⟨X,x,hg⟩ := launch D blank_room (fun _ => mainPage) w.cell hb
  let G : Garden X w := ⟨x,hg⟩
  obtain ⟨_,_,_,m,hm⟩ := acquire X.start h G.t G.t_aug
  exact ⟨_,_,G.next m, by rwa [Garden.next_t]⟩

end

/-! ## Procurement and supply -/

namespace Plan

variable {r z : ℝ} (pl : Plan p J q r)

def Affordable (τ : ℝ) (n : ℕ) : Prop :=
  ∀ j, beta n/τ + q*beta n ≤ r * botRad (pl.test j).toBand

theorem affordable_eventually : ∀ᶠ n in atTop, pl.Affordable τ n := by
  unfold Affordable
  refine eventually_all.mpr (fun j => ?_)
  have h : Tendsto beta atTop (𝓝 0) := by unfold beta; scale_rate
  exact ((h.div_const τ).add (h.const_mul (q:ℝ))).eventually (ge_mem_nhds
    (by simpa using! mul_pos pl.pos (botRad_pos (pl.test j).toBand)))

theorem buy_target (ε : ℝ) (hf : pl.Affordable τ n)
    (H : Petition X p S q n) (j) (ha : D.a < botRad (pl.test j).toBand) :
    Buy (fun Y => Y.V (1+r)
      (X.part mainPage (target pl.w (lens ε) J q r (p.dst j).toFoot) (H.test j))
      (beta n/τ)) (tileMass (lens ε) (pl.test j)) := by
  rw [pl.eq,tileMass, ← tile_floor ha]
  refine buy_test (H.test_aug j) (H.test_v j)
    (fun z hz => (Tile.rad hz).2) (fun z hz => ?_)
  rw [add_sub_cancel_left]
  exact (hf j).trans (mul_le_mul_of_nonneg_left (Tile.rad hz).1 pl.pos.le)

variable {T : Tiles p pl.w η} {w : Pattern T ε n}

def slack (T : Tiles p pl.w η) (ε z : ℝ) : Prop :=
  (∑ j, tileMass (lens ε) (pl.test j)) + z + z <
    (1-r) * ∑ i, tileMass (lens ε) (T.tile i)

/-- Row price below all miniatures and test targets. -/
def Floor (T : Tiles p pl.w η) (n : ℕ) (a : ℝ) : Prop :=
  (∀ j, a < botRad (pl.test j).toBand) ∧
    (∀ i, a < botRad (T.tile i).toBand / zoom n)

theorem floor (w : Pattern T ε n) : ∃ a > 0, pl.Floor T n a := by
  have h : ∀ᶠ a in 𝓝 0, pl.Floor T n a :=
    (eventually_all.mpr (fun _ => gt_mem_nhds (botRad_pos _))).and
      (eventually_all.mpr (fun _ => gt_mem_nhds (div_pos (botRad_pos _) w.zp)))
  exact ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

variable [Nonempty d]

theorem contract (G : Garden X w)
    (hf : pl.Affordable τ n) (hz : 0 < z) (hs : pl.slack T ε z) (ha : pl.Floor T n D.a)
    (he : Cheap.{v} pl.w (lens ε) p S K q n z) :
    Contract G.platform S J K q r τ := by
  refine ⟨G.position (by norm_num) G.seeds.two, fun H => ?_⟩
  obtain ⟨_,hb⟩ := w.cap D.a
  have hr : 1+r ∈ Set.Icc (0:ℝ) 2 := by constructor <;> linarith [pl.pos,pl.small]
  obtain ⟨Y,c,⟨⟨ht,he⟩,hm⟩,hc,_,hv,hv'⟩ := G.seeds.balance hr hb
    (((buy_all (fun j => pl.buy_target ε hf H j (ha.1 j))).and (he H)).and
      (G.light_survival (J := J) z hz)) (by
        have hf i : Market.rmass (region D.a (w.cell i)) = tileMass (lens ε) (T.tile i) :=
          mini_mass w.zp (ha.2 i)
        rw [show 2-(1+r) = 1-r by ring]
        simpa only [hf] using! hs)
  have h1 : 1 ≤ c := by linarith [pl.pos]
  exact ⟨Y,c,G.position h1 hv, hm c h1 hv hv',
    fun j => (ht j).slope hc.le, fun i => he i c h1⟩

theorem available (w : Pattern T ε n)
    (hf : pl.Affordable τ n) (hz : 0 < z) (hs : pl.slack T ε z)
    (he : Cheap.{v} pl.w (lens ε) p S K q n z) (hw : W ≤ pl.w) :
    Available.{v} p S J K q W r τ η n := by
  obtain ⟨a,ha,hfloor⟩ := pl.floor w
  refine ⟨a,ha,?_⟩
  rintro Op _ _ _ D rfl Z h
  obtain ⟨_,_,G,hm⟩ := plant w D Z h
  exact ⟨_,_,G.platform,hw,pl.contract G hf hz hs hfloor he,hm⟩

end Plan

/-- Supply of platforms at the chosen resolution. -/
theorem supply [Nonempty d] (p : Test P) (S : Finset P.Letter) (J K q : ℕ) :
    Supply.{v} p S J K q := by
  obtain ⟨r,hp,hr⟩ := make_plan p J q
  refine ⟨r,hp,?_⟩
  intro W τ η _ _ he hs
  obtain ⟨pl,hw⟩ := hr W
  obtain ⟨T⟩ := tiles p pl.w he hs
  obtain ⟨ε,hf,hp⟩ := ((pl.focus T.mass).and (pattern T he hs)).exists
  obtain ⟨z,hz,hs⟩ : ∃ z > 0, pl.slack T ε z := by
    unfold Plan.slack
    generalize (∑ j, tileMass (lens ε) (pl.test j)) = a at *
    generalize ((1-r) * ∑ i, tileMass (lens ε) (T.tile i)) = b at *
    exact ⟨(b-a)/3,by linarith,by linarith⟩
  filter_upwards [hp, pl.affordable_eventually (τ := τ),
    cheap_eventually.{v} (p := p) (S := S) (K := K) (q := q) pl.w (lens ε) hz]
    with n w ht he
  exact pl.available w ht hz hs he hw

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
