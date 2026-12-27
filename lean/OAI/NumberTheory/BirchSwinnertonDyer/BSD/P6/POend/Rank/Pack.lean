module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Mail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Defs

/-!
# Packing middle-label tests into finite labels

`pack p b H` is the reduction, both copies, of row labels vanishing
in block K and lying in `H` on the middle block V; remaining labels
outside L unrestricted. We describe:

* its behavior under sums and matrix transport;
* how to test columns on it (`read_pack_le_tail`, `tail_le_read_pack`);
* the special case that H is a cycle (`pack_cycle`).

Using subgroup lattice operations (instead of naming subquotients)
is adapted to working with rank increments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank

open Ad.Cal Matrix

/-- Tail subgroup of twin labels. -/
def tail (b a : ℕ) : AddSubgroup (Twin b) where
  carrier := {t | ∀ d, 2 ^ a ∣ t d}
  zero_mem' := fun _ ↦ dvd_zero _
  add_mem' hx hy := fun d ↦ dvd_add (hx d) (hy d)
  neg_mem' hx := fun d ↦ dvd_neg.mpr (hx d)

lemma mem_tail {b a} {t} : t ∈ tail b a ↔ ∀ d, 2 ^ a ∣ t d := Iff.rfl

lemma tail_anti (b) : Antitone (tail b) :=
  fun _ _ h _ hx d ↦ (pow_dvd_pow _ h).trans (hx d)

lemma tail_zero (b) : tail b 0 = ⊤ := by
  ext; simp [mem_tail]

lemma tail_last (b) : tail b b = ⊥ := by
  have : (2 ^ b : ZMod (2^b)) = 0 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^b)
  ext; simp [mem_tail,this,funext_iff]

lemma mem_tail_mul {b a} {t} :
    t ∈ tail b a ↔ ∃ x : Twin b, t = (2 ^ a : ZMod (2^b)) • x := by
  constructor
  · intro ht
    choose x hx using ht
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩ d
    exact dvd_mul_right _ _

variable {ι : Type}

/-- Reduction to finite labels. -/
def post (b : ℕ) : (Fin 2 → L ι) →+ Mail b ι where
  toFun f i := PadicInt.toZModPow b (f i.2 i.1)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add ..

variable [DecidableEq ι] (p : Split ι) (b : ℕ)

/-- The subgroup of finite labels testing `H` in the middle block. -/
def pack (H : Cell p.V) : AddSubgroup (Mail b ι) where
  carrier := {y | ∃ f, post b f = y ∧ ∀ d, Split.Off p.K (f d) ∧ p.drop (f d) ∈ H}
  zero_mem' := ⟨0, map_zero _, fun _ ↦ ⟨fun _ _ ↦ rfl, H.zero_mem⟩⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,h⟩ ⟨g,rfl,k⟩
    exact ⟨_,map_add ..,fun d ↦ ⟨fun i hi ↦ by simp [(h d).1 hi,(k d).1 hi],
      H.add_mem (h d).2 (k d).2⟩⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,h⟩
    exact ⟨_,map_neg ..,fun d ↦ ⟨fun i hi ↦ by simp [(h d).1 hi], H.neg_mem (h d).2⟩⟩

omit [DecidableEq ι] in
lemma post_apply (f) (i : ι) (d) :
    post b f (i,d) = PadicInt.toZModPow b (f d i) := rfl

lemma mem_pack {H y} : y ∈ pack p b H ↔
    ∃ f, post b f = y ∧ ∀ d, Split.Off p.K (f d) ∧ p.drop (f d) ∈ H := Iff.rfl

lemma pack_mono : Monotone (pack p b) := by
  rintro H K sub _ ⟨f,rfl,h⟩
  exact ⟨f,rfl,fun d ↦ ⟨(h d).1,sub (h d).2⟩⟩

/-- Unpacked condition: zero on K and lifts on V. -/
lemma mem_pack_iff {H y} : y ∈ pack p b H ↔
    (∀ i ∈ p.K, ∀ d, y (i,d) = 0) ∧
    ∀ d, ∃ x ∈ H, ∀ i : p.V, y (i,d) = PadicInt.toZModPow b (x i) := by
  constructor
  · rintro ⟨f,rfl,h⟩
    exact ⟨fun _ hi d ↦ by rw [post_apply, (h d).1 hi, map_zero],
      fun d ↦ ⟨_,(h d).2,fun _ ↦ rfl⟩⟩
  · rintro ⟨off,lift⟩
    choose x hx using lift
    let f : Fin 2 → L ι := fun d i ↦
      if h : i ∈ p.V then x d ⟨i,h⟩ else (y (i,d)).val
    refine ⟨f,?_,fun d ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
    · ext ⟨i,d⟩
      rw [post_apply]
      dsimp [f]; split
      · exact ((hx d).2 ⟨_,by assumption⟩).symm
      · simp
    · have h : i ∉ p.V := fun v ↦ (p.is_middle.mp v).2 hi
      simp [f,h,off i hi]
    · rw [show p.drop (f d) = x d from funext fun i ↦ by simp [f,p.drop_apply,i.property]]
      exact (hx d).1

lemma mem_pack_top {y} : y ∈ pack p b ⊤ ↔ ∀ i ∈ p.K, ∀ d, y (i,d) = 0 := by
  rw [mem_pack_iff]
  exact ⟨And.left,fun off ↦
    ⟨off,fun d ↦ ⟨fun i ↦ (y (i,d)).val, Submodule.mem_top, fun i ↦ by simp⟩⟩⟩

lemma mem_pack_bot {y} : y ∈ pack p b ⊥ ↔ ∀ i ∈ p.L, ∀ d, y (i,d) = 0 := by
  simp only [mem_pack_iff,Submodule.mem_bot, exists_eq_left, Pi.zero_apply,map_zero]
  constructor
  · rintro ⟨k,v⟩ i hi d
    by_cases h : i ∈ p.K
    · exact k i h d
    exact v d ⟨i,p.is_middle.mpr ⟨hi,h⟩⟩
  · exact fun o ↦ ⟨fun _ hi ↦ o _ (p.sub hi),fun d i ↦ o _ (p.in_L i) d⟩

lemma mem_pack_single (j : p.V) {y} :
    y ∈ pack p b (cycle (Pi.single j 1) 0) ↔
    ∀ i ∈ p.L, i ≠ j → ∀ d, y (i,d) = 0 := by
  rw [mem_pack_iff]
  constructor
  · rintro ⟨k,v⟩ i hi ne d
    by_cases h : i ∈ p.K
    · exact k i h d
    let u : p.V := ⟨i,p.is_middle.mpr ⟨hi,h⟩⟩
    have n : u ≠ j := fun e ↦ ne (congrArg Subtype.val e)
    obtain ⟨x,m,hx⟩ := v d
    obtain ⟨c,rfl⟩ := mem_cycle.mp m
    simpa [n] using hx u
  · intro off
    refine ⟨fun i hi ↦ off i (p.sub hi) (by rintro rfl; exact (p.not_in_K j) hi),
      fun d ↦ ⟨_,mem_cycle.mpr ⟨(y (j,d)).val,rfl⟩,fun i ↦ ?_⟩⟩
    by_cases e : i = j
    · subst i; simp
    simp [e,off i (p.in_L i) (fun h ↦ e (Subtype.ext h)) d]

lemma pack_sup (H K : Cell p.V) :
    pack p b (H ⊔ K) = pack p b H ⊔ pack p b K := by
  refine le_antisymm ?_
    (sup_le (pack_mono p b le_sup_left) (pack_mono p b le_sup_right))
  rintro _ ⟨f,rfl,h⟩
  choose x hx z hz sum using fun d ↦ Submodule.mem_sup.mp (h d).2
  let g d := p.embed (x d)
  refine AddSubgroup.mem_sup.mpr ⟨_,⟨g,rfl,fun d ↦
    ⟨p.off_K_embed _,by simpa [g] using hx d⟩⟩,_,⟨f-g,rfl,fun d ↦ ?_⟩,by simp⟩
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · simp [g,(h d).1 hi,p.off_K_embed _ hi]
  · simpa [g,← sum d] using hz d

lemma pack_cycle (e : L p.V) (a : ℕ) :
    pack p b (cycle e a) =
      pack p b ⊥ ⊔ (tail b a).map (sendWrite b (p.embed e)) := by
  have off (t) i (hi : i ∈ p.K) d :
      sendWrite b (p.embed e) t (i,d) = 0 := by
    simp [sendWrite_apply,p.off_K_embed _ hi]
  have wr (c : Fin 2 → ℤ_[2]) (d) (i : p.V) :
      sendWrite b (p.embed e) (fun r ↦ 2 ^ a * PadicInt.toZModPow b (c r)) (i,d) =
      PadicInt.toZModPow b ((c d • (2 ^ a : ℤ_[2]) • e) i) := by
    simp only [sendWrite_apply, p.embed_apply_self, Pi.smul_apply, smul_eq_mul,
      _root_.map_mul,map_pow,map_ofNat]
    ring
  apply le_antisymm
  · intro y hy
    obtain ⟨o,lift⟩ := (mem_pack_iff p b).mp hy
    have aux (d) : ∃ c : ℤ_[2], ∀ i : p.V,
        y (i,d) = PadicInt.toZModPow b ((c • (2 ^ a : ℤ_[2]) • e) i) := by
      obtain ⟨x,m,h⟩ := lift d
      obtain ⟨c,rfl⟩ := mem_cycle.mp m
      exact ⟨c,h⟩
    choose c hc using aux
    let t : Twin b := fun r ↦ 2 ^ a * PadicInt.toZModPow b (c r)
    refine AddSubgroup.mem_sup.mpr ⟨_, ?_, _, AddSubgroup.mem_map.mpr
      ⟨t,fun d ↦ dvd_mul_right _ _,rfl⟩, sub_add_cancel ..⟩
    rw [mem_pack_iff]
    refine ⟨fun i hi d ↦ by simp [o i hi d, off _ i hi d],
      fun d ↦ ⟨_,Submodule.zero_mem _, fun i ↦ ?_⟩⟩
    simp only [Pi.sub_apply, hc d, t, wr, sub_self, Pi.zero_apply,map_zero]
  · refine sup_le (pack_mono p b bot_le) ?_
    intro y hy
    obtain ⟨t,ht,rfl⟩ := AddSubgroup.mem_map.mp hy
    rw [mem_pack_iff]
    refine ⟨off t, ?_⟩
    obtain ⟨x,rfl⟩ := mem_tail_mul.mp ht
    let c d : ℤ_[2] := (x d).val
    have tc : (2 ^ a : ZMod (2^b)) • x =
        fun r ↦ 2 ^ a * PadicInt.toZModPow b (c r) := by
      ext; simp [c]
    rw [tc]
    exact fun d ↦ ⟨_, mem_cycle.mpr ⟨c d,rfl⟩, wr c d⟩

lemma write_mem_pack {H} {e} (he : e ∈ H) (t : Twin b) :
    sendWrite b (p.embed e) t ∈ pack p b H := by
  have le : pack p b (cycle e 0) ≤ pack p b H :=
    pack_mono p b (cycle_le.mpr (by simpa))
  rw [pack_cycle, tail_zero] at le
  exact (sup_le_iff.mp le).2 (AddSubgroup.mem_map.mpr ⟨t,AddSubgroup.mem_top _,rfl⟩)

variable [Fintype ι]

lemma read_pack_le_tail {H : Cell p.V} {x : L p.V} {a : ℕ}
    (h : ∀ e ∈ H, 2 ^ a ∣ e ⬝ᵥ x) :
    (pack p b H).map (sendRead b (p.embed x)) ≤ tail b a := by
  intro t ht
  obtain ⟨_,⟨f,rfl,hf⟩,rfl⟩ := AddSubgroup.mem_map.mp ht
  intro d
  have eq : sendRead b (p.embed x) (post b f) d =
      PadicInt.toZModPow b (p.drop (f d) ⬝ᵥ x) := by
    rw [← p.dot_embed, dotProduct_comm, RingHom.map_dotProduct]; rfl
  obtain ⟨q,hq⟩ := h _ (hf d).2
  rw [eq,hq, _root_.map_mul,map_pow,map_ofNat]
  exact dvd_mul_right ..

lemma tail_le_read_pack {H : Cell p.V} {x : L p.V} {a : ℕ}
    (h : ∃ e ∈ H, e ⬝ᵥ x ∣ 2 ^ a) :
    tail b a ≤ (pack p b H).map (sendRead b (p.embed x)) := by
  obtain ⟨e,he,c,hc⟩ := h
  intro t ht
  obtain ⟨z,rfl⟩ := mem_tail_mul.mp ht
  refine AddSubgroup.mem_map.mpr ⟨_,write_mem_pack p b he (PadicInt.toZModPow b c • z), ?_⟩
  rw [sendRead_sendWrite, p.embed_dot, p.drop_embed, ← mul_smul,
    ← _root_.map_mul, ← hc, map_pow, map_ofNat]

/-! ### Matrix transport -/

omit [DecidableEq ι] in
lemma send_post {κ : Type} (g : Matrix ι κ ℤ_[2]) (f) :
    send b g (post b f) = post b (fun d ↦ f d ᵥ* g) := by
  ext ⟨i,d⟩
  rw [post_apply, vecMul, dotProduct_comm, RingHom.map_dotProduct]
  rfl

lemma send_pack_le (g : Matrix ι ι ℤ_[2]) (hg : p.Stable g)
    {H K : Cell p.V} (inc : H.map (p.mid g).vecMulLinear ≤ K) :
    (pack p b H).map (send b g) ≤ pack p b K := by
  intro y hy
  obtain ⟨_,⟨f,rfl,h⟩,rfl⟩ := AddSubgroup.mem_map.mp hy
  rw [send_post]
  refine ⟨_,rfl,fun d ↦ ⟨hg.K.vecMul (h d).1, inc ?_⟩⟩
  rw [hg.drop_vecMul (h d).1]
  exact Submodule.mem_map.mpr ⟨_,(h d).2,rfl⟩

lemma send_pack {g h : Matrix ι ι ℤ_[2]} (sg : p.Stable g) (sh : p.Stable h)
    (gh : g*h = 1) (hg : h*g = 1)
    (H : Cell p.V) :
    (pack p b H).map (send b g) = pack p b (H.map (p.mid g).vecMulLinear) := by
  refine le_antisymm (send_pack_le p b g sg le_rfl) ?_
  have inc : (H.map (p.mid g).vecMulLinear).map (p.mid h).vecMulLinear ≤ H := by
    intro _ hx
    obtain ⟨_,hy',rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨x,hx',rfl⟩ := Submodule.mem_map.mp hy'
    simpa [← sg.mid_mul sh, gh] using hx'
  intro y hy
  refine AddSubgroup.mem_map.mpr ⟨send b h y, send_pack_le p b h sh inc
    (AddSubgroup.mem_map.mpr ⟨y,hy,rfl⟩), ?_⟩
  rw [← AddMonoidHom.comp_apply, ← send_mul, hg, send_one]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank
