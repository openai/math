module

public import OAI.NumberTheory.BSD.C04.Cells.TapeLim
public import OAI.NumberTheory.BSD.C04.Cells.RepAPI
import OAI.NumberTheory.BSD.C04.Cells.LimitSurj
import OAI.NumberTheory.BSD.C02.Tape.HubRad

noncomputable section

namespace OAI.NumberTheory.BSD.C04

open C02 C02.Hub ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.AR Filter Topology

namespace ProjProof

variable {C : ℝ}

section

variable {s : Scale} {K : NF} (H : Hub C s K)
  {X Y : Coord s} {w w' : ℝ} {a : Tbl X Y ℂ}

lemma surj_neg (a : Tbl X Y ℂ) (hw : w' ≤ 0) :
    Function.Surjective (H.act w w' a) := by
  refine Hom.range_eq_top.mp (eq_of_len le_top ?_)
  rw [Stage.Obj.len_top, H.vol, Coord.tape_rate, max_eq_right hw, mul_zero]
  exact len_nonneg _

lemma surj_of_cell [CellAPI]
    (h : ∀ B : Box, B.m ≤ w' → ∀ c : Tint, c.F ≤ K →
      (H.act w w' a).map (H.cell X w B c) = H.cell Y w' B c) :
    Function.Surjective (H.act w w' a) := by
  rcases le_or_gt w' 0 with hw | hw
  · exact surj_neg H _ hw
  obtain ⟨B, hB⟩ : ∃ B : Box, B.m = w' :=
    ⟨⟨default, w'/_, div_pos hw (Band.ell_pos default)⟩,
      div_mul_cancel₀ _ (Band.ell_pos _).ne'⟩
  have hb : H.box Y w' B = ⊤ := by
    apply eq_of_len_eq le_top
    rw [H.len_box _ hB.le, Stage.Obj.len_top, H.vol, Coord.tape_rate,
      max_eq_left hw.le, hB]
    rfl
  refine Hom.range_eq_top.mp (top_unique ?_)
  rw [← hb, box]
  refine iSup_le fun g => ?_
  rw [← h _ hB.le _ le_rfl]
  exact (H.act w w' a).map_mono le_top

variable [CellAPI] [RepAPI]

lemma matrix_surj (ha : a.Price K (w - w'))
    (hfull : ∀ᶠ n in divF, Function.Injective (a n).mulVec) :
    Function.Surjective (H.act w w' a) := by
  refine surj_of_cell H (fun B hB c hc => ?_)
  have hw := hB.trans (sub_nonneg.mp ha.nonneg)
  refine Represents.eq (?_) (H.represents_cell _ hc hB)
  exact ((H.represents_cell _ hc hw).map hB ha).congr (fun _ _ =>
    hfull.mono (fun n hn x => by rw [← hn.eq_iff (a := x), Matrix.mulVec_zero]))

lemma ident_surj (hw : w' ≤ w) :
    Function.Surjective (H.act w w' (Tbl.ident X ℂ)) :=
  surj_of_cell H (fun _ hB _ hc =>
    ((H.represents_cell _ hc (hB.trans hw)).ident hB hw).eq (H.represents_cell _ hc hB))

end

variable {ι : Type} {u : Ultrafilter ι} {s : ι → Scale} {K : ι → NF}
  {H : ∀ i, Hub C (s i) (K i)} {X Y : ∀ i, Coord (s i)} {w w' : ℝ} {k : ι → ℝ}

lemma vol_limit (M : TapeLim u H X w k) (hw : 0 < w) :
    Tendsto (fun i => k i * (X i).vol (K i)) u (𝓝 (total M.a.L / w)) := by
  refine (M.total_lim.div_const w).congr fun i => ?_
  rw [← total, total_tapeCA, max_eq_left hw.le, ← mul_assoc,
    mul_div_cancel_right₀ _ hw.ne']

lemma sub (M : TapeLim u H X w k) (hw : w ≤ 0) : Subsingleton M.a.L := by
  have h : total M.a.L = 0 :=
    tendsto_nhds_unique M.total_lim (tendsto_const_nhds.congr fun i => by
      rw [← total, total_tapeCA, max_eq_right hw, mul_zero, mul_zero])
  exact subsingleton_of_bot_eq_top (len_eq_zero.mp h).symm

section

variable [CellAPI] [RepAPI] [UFree u] (P : TinyMatrix u K X Y)
  (M : TapeLim u H X w k) (N : TapeLim u H Y w k)

lemma proj_exists : ∃ q : M.a.Surj N.a,
    ∀ x : ∀ i, ((H i).T (X i) (w + P.r i)).Cut,
    q.push (M.r₁.lim (fun i =>
      ((H i).act (w + P.r i) w (Tbl.ident (X i) ℂ)).map (x i))) =
    N.r₁.lim (fun i => ((H i).act (w + P.r i) w (P.a i)).map (x i)) := by
  rcases le_or_gt w 0 with hw | hw
  · obtain ⟨q, -⟩ := first_surj (fun i => (H i).toFullPages) M N
      (fun i => (P.a i).write (K i) w w)
      (.of_forall (fun i => surj_neg (H i) (P.a i) hw))
    exact ⟨q, fun _ => (sub N hw).allEq ..⟩
  let A := fun i => (H i).tapeCA (X i) (w + P.r i)
  have ht : Tendsto (fun i => k i * total (A i).L) u (𝓝 (total M.a.L)) := by
    have hwp : Tendsto (fun i => max (w + P.r i) 0) u (𝓝 w) := by
      simpa [max_eq_left hw.le] using
        (P.r_lim.const_add w).max (tendsto_const_nhds (x := (0 : ℝ)))
    have h := (vol_limit M hw).mul hwp
    rw [div_mul_cancel₀ _ hw.ne'] at h
    exact h.congr fun i => by dsimp only [A]; rw [mul_assoc, total_tapeCA]
  let M' := firstModel M.exhausts A k M.k_pos ht.isBoundedUnder_le
  obtain ⟨q₀, h₀, -⟩ := first_surj (fun i => (H i).toFullPages) M' M
    (fun i => (Tbl.ident (X i) ℂ).write (K i) (w + P.r i) w)
    (P.price.mono fun i hi => ident_surj (H i) (le_add_of_nonneg_right hi.nonneg))
  obtain ⟨q, h, -⟩ := first_surj (fun i => (H i).toFullPages) M' N
    (fun i => (P.a i).write (K i) (w + P.r i) w)
    ((P.price.and P.full).mono fun i hi =>
      matrix_surj (w := w + P.r i) (w' := w) (H i) (by simpa using hi.1) hi.2)
  have hk : q₀.ker = ⊥ := q₀.ker_eq_bot.mpr (tendsto_nhds_unique M'.total_lim ht)
  have hle : q₀.ker ≤ q.ker := hk.le.trans bot_le
  refine ⟨q₀.desc q hle, fun x => ?_⟩
  simpa only [h₀, h] using q₀.desc_push_push q hle (M'.r₁.lim x)

def proj := (proj_exists P M N).choose

lemma proj_push_lim (x : ∀ i, ((H i).T (X i) (w + P.r i)).Cut) :
    (proj P M N).push (M.r₁.lim (fun i =>
      ((H i).act (w + P.r i) w (Tbl.ident (X i) ℂ)).map (x i))) =
    N.r₁.lim (fun i => ((H i).act (w + P.r i) w (P.a i)).map (x i)) :=
  (proj_exists P M N).choose_spec x

omit [UFree u] in
lemma repr (x : M.a.L) :
    ∃ y : ∀ i, ((H i).T (X i) (w + P.r i)).Cut,
      M.r₁.lim (fun i => ((H i).act (w + P.r i) w (Tbl.ident (X i) ℂ)).map (y i)) = x := by
  obtain ⟨x, rfl⟩ := M.r₁.surj x
  exact ⟨fun i => ((H i).act (w + P.r i) w (Tbl.ident (X i) ℂ)).comap (x i),
    M.r₁.lim_congr (P.price.mono fun i hi => Hom.map_comap_of_surjective
      (ident_surj (H i) (le_add_of_nonneg_right hi.nonneg)) _)⟩

end

section
variable (M : TapeLim u H X w k) (N : TapeLim u H X w' k)
  (p : Nat.Primes) (hle : w' ≤ w)

lemma rad_exists (hle : w' ≤ w) :
    ∃ q : M.a.Surj N.a,
      (∀ x, q.push (M.r₁.lim x) =
        N.r₁.lim (fun i => ((H i).rad (X i) w w' p).map (x i))) ∧
      q.ker = M.r₁.lim (fun i => ((H i).rad (X i) w w' p).ker) :=
  first_surj (fun i => (H i).toFullPages) M N
    (fun i => (Tbl.radix (X i) ℂ p (w - w')).write (K i) w w')
    (.of_forall fun i => (H i).rad_surjective _ _ hle)

def rad := (rad_exists M N p hle).choose

lemma rad_push_lim (x) :
    (rad M N p hle).push (M.r₁.lim x) =
      N.r₁.lim (fun i => ((H i).rad (X i) w w' p).map (x i)) :=
  (rad_exists M N p hle).choose_spec.1 x

lemma rad_ker : (rad M N p hle).ker = M.prim p (w - w') :=
  (rad_exists M N p hle).choose_spec.2.trans
    (M.r₁.lim_congr (.of_forall fun i => (H i).ker_rad _ _ hle))

lemma rad_push_prim_self (t : ℝ) :
    (rad M N p hle).push (M.prim p t) = N.prim p (t - (w - w')) := by
  rw [AmbientModel.prim, rad_push_lim]
  exact N.r₁.lim_congr (.of_forall fun i => (H i).rad_map_prim_same _ _ hle _)

lemma rad_push_prim_of_ne {p q : Nat.Primes} (hpq : p ≠ q) (hle : w' ≤ w) (t : ℝ) :
    (rad M N p hle).push (M.prim q t) = N.prim q t := by
  rw [AmbientModel.prim, rad_push_lim]
  exact N.r₁.lim_congr (.of_forall fun i => (H i).rad_map_prim_ne _ hpq hle _)
end

lemma radial {s : Scale} {K : NF} (H : Hub C s K)
    {X Y : Coord s} (p : Nat.Primes) (hle : w' ≤ w)
    {r : ℝ} {a : Tbl X Y ℂ} (ha : a.Price K r) (x) :
    (H.rad Y w w' p).map ((H.act (w+r) w a).map x) =
      (H.act (w'+r) w' a).map ((H.rad X (w+r) (w'+r) p).map x) := by
  rw [← Hom.comp_map, H.rad_act p (add_le_add_left hle r) (by abel)
    (by simpa using ha), Hom.comp_map]

section

variable [CellAPI] [RepAPI] [UFree u] (P : TinyMatrix u K X Y)
  (M : TapeLim u H X w k) (N : TapeLim u H Y w k)

lemma square (M' : TapeLim u H X w' k) (N' : TapeLim u H Y w' k)
    (p : Nat.Primes) (hle : w' ≤ w) :
    (proj P M' N').comp (rad M M' p hle) = (rad N N' p hle).comp (proj P M N) := by
  refine Ambient.Surj.ext fun x => ?_
  obtain ⟨y, rfl⟩ := repr P M x
  let y' := fun i => ((H i).rad (X i) (w + P.r i) (w' + P.r i) p).map (y i)
  rw [Ambient.Surj.comp_push, Ambient.Surj.comp_push, rad_push_lim,
    proj_push_lim, rad_push_lim]
  refine Eq.trans ?_ ((proj_push_lim P M' N' y').trans ?_)
  · exact congrArg _ (M'.r₁.lim_congr (P.price.mono fun i hi =>
      radial _ p hle ((Tbl.price_ident _ _).mono hi.nonneg) _))
  · exact N'.r₁.lim_congr (P.price.mono fun i hi => (radial _ p hle hi _).symm)

lemma proj_push_prim_le (p : Nat.Primes) (t : ℝ) :
    (proj P M N).push (M.prim p t) ≤ N.prim p t := by
  rcases le_or_gt w 0 with hw | hw
  · exact ((sub N hw).allEq ..).le
  let w' := w - max t 0
  have hle : w' ≤ w := sub_le_self _ (le_max_right _ _)
  let M' := tapeLim H X w' M.exhausts M.k_pos (vol_limit M hw)
  let N' := tapeLim H Y w' N.exhausts N.k_pos (vol_limit N hw)
  have h : (rad M M' p hle).ker = M.prim p t := (rad_exists M M' p hle).choose_spec.2
  have h' : (rad N N' p hle).ker = N.prim p t := (rad_exists N N' p hle).choose_spec.2
  rw [← h, ← h', ← Ambient.Surj.push_eq_bot, ← Ambient.Surj.comp_push,
    ← square P M N M' N' p hle, Ambient.Surj.comp_push,
    Ambient.Surj.push_ker, Ambient.Surj.push_bot]
end

@[implicit_reducible] public def api [CellAPI] [RepAPI] : TapeProjAPI where
  rad := rad
  rad_push_lim := rad_push_lim
  rad_ker := rad_ker
  rad_push_prim_self := rad_push_prim_self
  rad_push_prim_of_ne := rad_push_prim_of_ne
  proj := proj
  proj_push_lim := proj_push_lim
  proj_push_prim_le := proj_push_prim_le
  square := square

end ProjProof

end OAI.NumberTheory.BSD.C04
