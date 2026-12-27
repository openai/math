module
-- Includes volume lemmas.

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Testing depth on coordinate blocks

And doing a change of basis on a scene: replace coordinates by
the coefficients in an adapted basis, test on a prefix of leading
positions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Grid.Panel

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat
open scoped Classical

variable {σ : Scale} (c : Coords σ) (p q : ∀ n, c n → Prop)

def cols : Coords σ :=
  ⟨⟨fun n ↦ {j // p n j}⟩, Index.fits_of_le c
    (Eventually.of_forall fun _ ↦ Fintype.card_le_of_injective _ Subtype.val_injective)⟩

variable {F : Level} (v : Place F)

def sel : Mat c (cols c p) v.Completion :=
  fun _ ↦ Matrix.of fun i j ↦ if i.val = j then 1 else 0

lemma safe {d t : ℝ} (le : t ≤ d) : Safe σ 0 d 0 t (sel c p v) := by
  apply Safe.of_shorter _ le
  rw [sub_self]
  apply LocalBound.of_constant (C := 1)
  apply Eventually.of_forall
  rintro n ⟨i,j⟩
  simp [sel]; split <;> simp

def arrow (d t : ℝ) :=
  slotMap c (cols c p) F v 0 d 0 t (sel c p v)

def test (d t : ℝ) :=
  kernelSubobject (arrow c p v d t)

variable {I : Index}

lemma run_sel (x : Lists I c v.Completion) (n i j) :
    run (sel c p v) x n i j = x n i j.val := by
  simp [run,sel,Matrix.mulVec,dotProduct]

variable {d s t : ℝ}

lemma in_test (le : t ≤ d) {x : Lists I c v.Completion} (hx : LocalBB σ 0 x) :
    In (slotRead c F v 0 d I x) (test c p v d t) ↔
      ∀ᶠ r in pairs σ I, ∀ j, p _ j → ‖delta x r j‖ ≤ σ.rad r.n (-t) := by
  rw [test,in_kernel,arrow,slotMap_read (safe c p v le) hx,
    slotRead_eq_zero ((safe c p v le).run hx),near_iff_pairs]
  apply eventually_congr
  apply Eventually.of_forall
  intro r
  simp only [delta, Pi.sub_apply, run_sel, zero_sub]
  exact ⟨fun h j hj ↦ h ⟨j,hj⟩,fun h j ↦ h _ j.property⟩

lemma epi (le : t ≤ d) : Epi (arrow c p v d t) := by
  apply epi_of_app
  intro I z
  obtain ⟨x,hx,rfl⟩ := slotRead_surj z
  let y : Lists I c v.Completion := fun n i j ↦ if h : p n j then x n i ⟨j,h⟩ else 0
  have hy : LocalBB σ 0 y := by
    intro ε hε
    filter_upwards [hx ε hε] with n hn
    rintro ⟨i,j⟩
    change ‖y n i j‖ ≤ _
    unfold y
    split
    · exact hn (i,_)
    · rw [norm_zero]; exact (σ.rad_pos ..).le
  refine ⟨_, (slotMap_read (safe c p v le) hy).trans ?_⟩
  congr 1
  funext n i j
  rw [run_sel]
  exact _root_.dite_eq_left j.property

lemma anti (h : ∀ n j, p n j → q n j) (hst : s ≤ t) (ht : t ≤ d) :
    test c q v d t ≤ test c p v d s := by
  apply le_of_in
  intro I z
  obtain ⟨x,hx,rfl⟩ := slotRead_surj z
  rw [in_test c q v ht hx, in_test c p v (hst.trans ht) hx]
  exact fun m ↦ m.mono fun _ hm j hj ↦
    (hm _ (h _ j hj)).trans (σ.rad_mono _ (neg_le_neg hst))

lemma split (hst : s ≤ t) (ht : t ≤ d) :
    test c p v d s ≤ test c p v d t ⊔ test c q v d s := by
  apply le_of_in
  intro I z
  obtain ⟨x,hx,rfl⟩ := slotRead_surj z
  have hs := hst.trans ht
  rw [in_sup, in_test c p v hs hx]
  intro h
  let y : Lists I c v.Completion := fun n i j ↦ if p n j then x n i j else 0
  have hy : LocalBB σ 0 y := by
    intro ε hε
    filter_upwards [hx ε hε] with n hn
    rintro ⟨i,j⟩
    change ‖y n i j‖ ≤ _
    unfold y
    split
    · exact hn (i,_)
    · rw [norm_zero]; exact (σ.rad_pos ..).le
  refine ⟨_,_, (in_test c p v ht (hx.sub hy)).mpr ?_, (in_test c q v hs hy).mpr ?_, ?_⟩
  · exact Eventually.of_forall fun r j hj ↦ by simpa [delta,y,hj] using (σ.rad_pos r.n (-t)).le
  · filter_upwards [h] with r hr j _
    by_cases hj : p r.n j
    · simpa [delta,y,hj] using hr _ hj
    · simpa [delta,y,hj] using (σ.rad_pos r.n (-s)).le
  · rw [←slotRead_add (hx.sub hy) hy, sub_add_cancel]

lemma cost (ht : t ≤ d) {X : CountCat σ} (f : X ⟶ slot c F v 0 d) [Epi f] :
    size (⊤ : Subobject X) - size (pull f (test c p v d t)) =
      (cols c p).volume * F.degree * F.mass v * t⁺ := by
  have := epi c p v ht
  rw [test, ← pull_bot, ← pull_comp, pull_bot, size_top,
    ← size_kernel_add_rk (f ≫ arrow c p v d t), add_sub_cancel_left,
    rk_of_epi, len_slot, Level.mass, mul_assoc (cols c p).volume (F.degree:ℝ),
    mul_div_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')]

/-! ## Change to adapted coordinates -/

variable (S : Spot F) (M N : Mat c c)

def turn (d : ℝ) :=
  slotMap c c F S.place 0 d 0 d (localMat F S.place M)

lemma norm {x : Qbar} (hx : x ∈ F.toIntermediateField) :
    ‖localize F S.place x‖ = S.abs x := by
  have h := norm_localize F S.w hx
  rw [S.res] at h
  exact h

def OK : Prop :=
  ∀ᶠ n in σ.f, ∀ i j, S.OK (M n i j)

lemma good (h : OK c S M) (d : ℝ) :
    Safe σ 0 d 0 d (localMat F S.place M) := by
  apply Safe.of_shorter _ le_rfl
  rw [sub_self]
  apply LocalBound.of_constant (C := 1)
  filter_upwards [show ∀ᶠ n in σ.f, ∀ i j, S.OK (M n i j) from h] with n hn
  rintro ⟨i,j⟩
  exact (norm S (hn i j).1).trans_le (hn i j).2

lemma comp [∀ n, DecidableEq (c n)] (h : OK c S M) (g : OK c S N)
    (e : ∀ᶠ n in σ.f, M n * N n = 1) (d : ℝ) :
    turn c S N d ≫ turn c S M d = 𝟙 _ := by
  have a := good c S M h d
  have b := good c S N g d
  rw [turn,turn,slotMap_comp b a,← slotComp_refl,
    ← slotMap_one le_rfl le_rfl]
  apply slotMap_congr (a.mul b c.slow)
  unfold OK at h
  filter_upwards [h,e] with n hn he
  ext i j
  have ht := congrArg (localize F S.place) (congrArg (fun m ↦ m i j) he)
  simp only [Matrix.mul_apply,map_sum,
    localize_mul F S.place (hn _ _).1] at ht
  exact ht.trans (by by_cases h : i = j <;> simp [Matrix.one_apply,h]; exact localize_one ..)

lemma turn_iso [∀ n, DecidableEq (c n)] (h : OK c S M) (g : OK c S N)
    (e : ∀ᶠ n in σ.f, M n * N n = 1) (f : ∀ᶠ n in σ.f, N n * M n = 1) (d : ℝ) :
    IsIso (turn c S M d) :=
  ⟨_,comp c S N M g h f d,comp c S M N h g e d⟩

lemma in_block (h : OK c S M) (le : t ≤ d) {a : Pole} (ha : a.Valid F)
    (hp : a.down F S.place ≤ 0) {x : Lists I c} (hx : BB σ F a x) :
    In (app I (evalSlot c F a S.place 0 d ≫ turn c S M d) (roomRead c F a I x))
        (test c p S.place d t) ↔
      ∀ᶠ r in pairs σ I, ∀ j, p _ j →
        S.abs ((M r.n).mulVec (delta x r) j) ≤ σ.rad r.n (-t) := by
  have g := (hx.loc _).mono hp
  have f := good c S M h d
  rw [app_comp, evalSlot_read ha hp hx, turn, slotMap_read f g, in_test _ _ _ le (f.run g)]
  apply eventually_congr
  unfold OK at h
  filter_upwards [(pairs_tendsto σ I).eventually h, BB.pairs_exact c hx ha] with r hr hb
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
  rw [delta_run, ← norm S]
  · simp [localMat,Matrix.mulVec,dotProduct,delta_localLists,localize_mul F S.place (hr j _).1]
  · exact sum_mem fun i _ ↦ mul_mem (hr j i).1 (hb i).1

end BSD.P2.Grid.Panel

namespace BSD.P2.Grid.Scene

open _root_.CategoryTheory CategoryTheory Filter SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat
variable {K : Type} [Fintype K] [DecidableEq K] {F : Level} {pens : K → Pencil}

open Subobject Panel
variable (B : Scene F pens) (L : Site F pens) (k : K)

/-! ## Prefix counts -/

lemma volume_tail (k : K) :
    Canvas.volume (fun j : {j // j ≠ k} => B.a j)⁺ = cross k B.a := by
  rw [posPart_eq_self.mpr (show (0 : {j // j ≠ k} → ℚ) ≤ _ from fun _ ↦ (B.wide _).le),
    Canvas.volume_eq_prod,cross]
  symm
  rw [Finset.prod_subtype (p := (· ≠ k)) _ (by simp)]
  exact Finset.prod_congr rfl fun j _ ↦ max_eq_left (B.wide.side_pos _).le

lemma volume_window (k : K) {m y} (h : B.canvas.Rows m y) :
    (B.canvas.window pens B.a k h).volume * F.degree = y * cross k B.a := by
  rw [Canvas.volume_window,volume_tail,show B.canvas.c = 1 by rfl,mul_one]
  exact div_mul_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')

private lemma vol_le {σ : Scale} (c d : Coords σ) (le : c.card ≤ᶠ[σ.f] d.card) :
    c.volume ≤ d.volume := by
  apply le_of_tendsto_of_tendsto c.tendsto d.tendsto
  filter_upwards [le] with n hn
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hn) (by positivity)) (σ.s_pos n).le

private lemma vol_add {σ : Scale} (c : Coords σ) (p : ∀ n, c n → Prop) :
    (cols c p).volume + (cols c (fun n j ↦ ¬p n j)).volume = c.volume := by
  refine (Coords.volume_eq c (((cols c p).tendsto.add
    (cols c (fun n j ↦ ¬p n j)).tendsto).congr ?_)).symm
  intro n
  classical
  have e : (cols c p).card n + (cols c (fun n j ↦ ¬p n j)).card n = c.card n := by
    unfold Index.card
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (p n))
  rw [← add_div, ←mul_add, ← Nat.cast_add, e]

/-- Prefix: closed right endpoint. -/
def early (y : ℝ) (n : ℕ) (j : B.Box n) : Prop := L.num j k ≤ (mag n:ℝ)*y

def upto (t : ℝ) (n) := Canvas.rows t n + 1

omit [Fintype K] [DecidableEq K] in
lemma rows {t : ℝ} (ht : 0 ≤ t) : B.canvas.Rows (upto t) t :=
  (show B.canvas.Rows (Canvas.rows t) t by
    simpa [posPart_of_nonneg ht] using Canvas.Rows.rows B.canvas t).add_one

private lemma pack (p : ∀ n, B.coords n → Prop) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᶠ n in B.σ.f, ∃ code : (pens k).HMon (B.deg n k) → ℕ,
      Function.Injective code ∧ ∀ j, p n j → code (j k) ≤ (mag n:ℝ) * t) :
    (cols B.coords p).volume * F.degree ≤ t * cross k B.a := by
  rw [← B.volume_window k (B.rows ht)]
  refine mul_le_mul_of_nonneg_right (vol_le _ _ ?_) (by positivity)
  filter_upwards [h] with n hn
  obtain ⟨f,hf,hp⟩ := hn
  rw [cast_mag] at hp
  refine Fintype.card_le_of_injective (fun j ↦
    (⟨f (j.val k), Nat.lt_succ_of_le (Nat.le_floor (hp _ j.property))⟩, fun i ↦ j.val i)) ?_
  intro j j' e
  apply Subtype.ext
  funext i
  obtain rfl|ne := eq_or_ne i k
  · exact hf (congrArg (fun x ↦ x.1.val) e)
  · exact congrFun (congrArg Prod.snd e) ⟨i,ne⟩

omit [DecidableEq K] in
lemma eventually_wide :
    ∀ᶠ n in B.σ.f, ((B.deg n k * (pens k).deg : ℕ):ℝ) = (mag n:ℝ) * (B.a k:ℝ) := by
  filter_upwards [B.eventually_mag] with n hn
  exact_mod_cast (show ((B.deg n k * (pens k).deg : ℕ) : ℚ) = mag n * B.a k by
    rw [Nat.cast_mul]; exact congrFun hn k)

lemma vol_early {y : ℝ} (hy : 0 ≤ y) (ha : y ≤ B.a k) :
    (cols B.coords (B.early L k y)).volume * F.degree = y * cross k B.a := by
  apply le_antisymm
  · apply B.pack k _ hy
    filter_upwards [B.eventually_dvd L] with n hn
    exact ⟨_, Site.tag_injective hn k, fun _ e ↦ e⟩
  · have w := B.volume_coords
    rw [← vol_add _ (B.early L k y),add_mul,area_cross k (B.wide k).le] at w
    have h := B.pack k (fun n j ↦ ¬B.early L k y n j) (sub_nonneg.mpr ha)
    apply (show _ → _ from fun e ↦ by linear_combination h e - w)
    filter_upwards [B.eventually_dvd L,B.eventually_wide k] with n hn hw
    refine ⟨fun i ↦ B.deg n k * (pens k).deg - L.tag k _ i,?_,fun j hj ↦ ?_⟩
    · intro i j e
      apply Site.tag_injective hn k
      have := Site.tag_le hn k i
      have := Site.tag_le hn k j
      dsimp only at e
      omega
    · rw [Nat.cast_sub (Site.tag_le hn k (j k)),hw,mul_sub,sub_le_sub_iff_left]
      exact le_of_not_ge hj

/-! ## Full-depth isomorphism -/

def coding : Mat B.coords B.coords := fun n ↦ L.encode (B.deg n)

lemma coding_ok : OK B.coords L.S (B.coding L) :=
  (B.eventually_dvd L).mono fun _ hn ↦ Site.encode_ok hn

def endpt (L : Site F pens) (p : Pole) := p.width / L.S.mass

variable (p : Pole)

def iso : B.room p ⟶ slot B.coords F L.S.place 0 (endpt L p) :=
  evalSlot B.coords F (base p) L.S.place 0 _ ≫ turn B.coords L.S (B.coding L) _

omit [Fintype K] [DecidableEq K] in
lemma zero_base : (base p).down F L.S.place = 0 := by
  rw [Pole.down_eq]
  simp [base,Pole.H_inl,AbsPlace.not_isArch_of_res (F.res_above L.S.place)]

instance : IsIso (B.iso L p) := by
  classical
  let (n : ℕ) : DecidableEq (B.coords n) :=
    inferInstanceAs (DecidableEq (Canvas.Frame pens (B.deg n)))
  have : IsIso (evalSlot B.coords F (base p) L.S.place 0 (endpt L p)) := by
    rw [← zero_base L p]
    apply isIso_evalSlot_at (base_valid F p)
    rw [width_base,← Spot.mass,endpt,posPart_def,max_mul_of_nonneg _ _ L.S.mass_pos.le,
      div_mul_cancel₀ _ L.S.mass_pos.ne',zero_mul]
    rfl
  have : IsIso (turn B.coords L.S (B.coding L) (endpt L p)) :=
    turn_iso _ _ _ (fun n ↦ L.decode (B.deg n)) (B.coding_ok L)
      ((B.eventually_dvd L).mono fun _ hn ↦ Site.decode_ok hn)
      ((B.eventually_dvd L).mono fun _ hn ↦ Site.encode_decode hn)
      ((B.eventually_dvd L).mono fun _ hn ↦ Site.decode_encode hn) _
  unfold iso
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Scene
