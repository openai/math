module

public import OAI.NumberTheory.BSD.C02.Compare.ToAlbum

/-!
# Playing patterns

It suffices to model the left row family by a signal up to scalar
score shifts, and identify the song tones as plucks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal
open Wisp Filter Topology
open scoped RankCircuits Classical

variable {K : Type} {A D : Slot}

def Wisp.Echo {α : Type} (x y : Wisp α) : Prop :=
  ∃ c, y = x.bonus c

namespace Wisp.Echo

variable {α β : Type} {x y z : Wisp α}

theorem refl (x : Wisp α) : x.Echo x := ⟨0,(bonus_zero _).symm⟩

theorem trans (h : x.Echo y) (k : y.Echo z) : x.Echo z := by
  obtain ⟨c,rfl⟩ := h; obtain ⟨d,rfl⟩ := k
  exact ⟨_,bonus_bonus ..⟩

theorem symm (h : x.Echo y) : y.Echo x := by
  obtain ⟨c,rfl⟩ := h; exact ⟨-c, by simp⟩

theorem send (h : x.Echo y) (f) : (x.send f).Echo (y.send f) := by
  obtain ⟨c,rfl⟩ := h; exact ⟨_,send_bonus ..⟩

theorem dilate (h : x.Echo y) (r) : (x.dilate r).Echo (y.dilate r) := by
  obtain ⟨c,rfl⟩ := h; exact ⟨_,dilate_bonus ..⟩

theorem pull {x y : Signal K α} (h : x.Echo y) (f : β → α) :
    (x.pull f).Echo (y.pull f) := by
  obtain ⟨c,rfl⟩ := h; exact ⟨_,pull_bonus ..⟩

theorem mul [Mul α] (h : x.Echo y) {a b} (k : Wisp.Echo a b) :
    (x * a).Echo (y * b) := by
  obtain ⟨c,rfl⟩ := h; obtain ⟨d,rfl⟩ := k
  exact ⟨c+d, by rw [mul_bonus, bonus_mul, bonus_bonus]⟩

theorem prod [CommMonoid α] {ι : Type*} {s : Finset ι} {x y : ι → Wisp α}
    (h : ∀ i, (x i).Echo (y i)) :
    (∏ i ∈ s, x i).Echo (∏ i ∈ s, y i) := by
  choose c hc using h
  exact ⟨∑ i ∈ s, c i, by simp only [hc, prod_bonus]⟩

end Wisp.Echo

def Encodes (p : Spit K A) (x : Signal K A) : Prop :=
  ∃ m : Silk Arena2 (A → K), p = m.spit A ∧ (mk m).Echo x

namespace Encodes
variable {p : Spit K A} {x : Signal K A}

theorem self (m : Silk Arena2 (A → K)) : Encodes (m.spit A) (mk m) := ⟨_,rfl,.refl _⟩

theorem echo (h : Encodes p x) {y} (k : x.Echo y) : Encodes p y :=
  let ⟨_,e,l⟩ := h; ⟨_,e,l.trans k⟩

theorem column [Field K] (b : Comb K A) : Encodes b.spit (column b 0) :=
  self (A := A) (.atom 0 b.score (fun i a => b.mat a i))

theorem reix (h : Encodes p x) (e : A ≃ D) :
    Encodes (p.reindex e) (x.pull e.symm) := by
  obtain ⟨m,rfl,k⟩ := h
  have g := k.pull e.symm
  rw [pull, map_mk] at g
  exact ⟨m.reindex e,rfl,g⟩

theorem dilate (h : Encodes p x) (r : ℝ) :
    Encodes (p.dilate r) (x.dilate r) := by
  obtain ⟨m,rfl,k⟩ := h
  have g := k.dilate r
  rw [dilate_mk] at g
  exact ⟨_,rfl,g⟩

theorem prod [Mul K] (h : Encodes p x) {q : Spit K D} {y} (k : Encodes q y) :
    Encodes (p.prod q) (x.pull Prod.fst * y.pull Prod.snd) := by
  obtain ⟨m,rfl,h⟩ := h; obtain ⟨n,rfl,k⟩ := k
  have g := (h.pull Prod.fst).mul (k.pull Prod.snd)
  simp only [pull, map_mk, mul_mk] at g
  exact ⟨m.kron n,rfl,g⟩

end Encodes

@[implicit_reducible]
def Wisp.offset {α : Type} (H : ℝ) (x : Wisp α) : Wisp α :=
  x.send (· + wall H)

variable {S : Slot}

namespace Tone

def bonus (c : ℝ) (x : Tone K S) : Tone K S :=
  ⟨x.line.bonus c, x.base.bonus c⟩

def Echo (x y : Tone K S) : Prop :=
  ∃ c, y = x.bonus c

theorem Echo.trans {x y z : Tone K S} (h : x.Echo y) (k : y.Echo z) : x.Echo z := by
  obtain ⟨c,rfl⟩ := h; obtain ⟨d,rfl⟩ := k
  exact ⟨c+d, by simp [bonus]⟩

variable [Field K]

theorem Echo.air {x y : Tone K S} (h : x.Echo y) {d : HeckeWeil.T.Tariff K} [Dry d]
    {P : HeckeWeil.T.Price Arena2 d} (live : y.base.Live) : x.air P = y.air P := by
  obtain ⟨c,rfl⟩ := h
  have lx : x.base.Live := by simpa only [bonus, Live, values_bonus] using live
  have e : (x.base.bonus c).real P = x.base.real P + c :=
    real_eq P (by rw [cost_bonus, WithBot.coe_add, lx.coe])
  simp only [Tone.air, rent, bonus, e, bonus_bonus]
  rw [neg_add_rev, add_neg_cancel_left]

theorem struck_echo {x y : Signal K A} (h : x.Echo y) (b : Comb K (A*S)) :
    (struck x b).Echo (struck y b) := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c, by simp [struck, bonus]⟩

theorem struck_reix (x : Signal K A) (e : A ≃ D) (b : Comb K (A*S)) :
    struck (x.pull e.symm) (b.reix (e.prodCongr (.refl _))) = struck x b := by
  rw [struck, pluck_reix, cap_pull e.symm.bijective, struck]

end Tone

section mirror
variable [Field K]

@[implicit_reducible]
def mirror (K : Type) [Field K] (A : Slot) : Silk Arena2 (A → K) :=
  .atom 0 (0 : (A*1 : Slot) → ℝ) (fun s a => if s = (a,()) then 1 else 0)

theorem mirror_spit : (mirror K A).spit A = Spray.origin K 1 A := rfl

theorem mirror_mk : mk (mirror K A) = record K 0 A := by
  rw [record, atom]
  symm
  refine mk_eq (Equiv.prodPUnit _).symm (fun s i j => ?_) (fun _ => rfl) (fun i => ?_)
  · change (s = 0 → i = j) ↔ (s = 0 → (i,()) = (j,()))
    simp
  · ext a
    refine if_ctx_congr ?_ (fun _ => rfl) (fun _ => rfl)
    exact ((Equiv.prodPUnit _).symm.injective.eq_iff).symm

variable (x : Silk Arena2 (A → K)) (H : ℝ)

theorem mk_rent :
    mk (Silk.cross H x (mirror K A)) = ((mk x).offset H).cap := by
  rw [cap, ← mirror_mk, offset, send_mk, mul_mk, trace, map_mk]
  refine mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl) (fun i => ?_)
  exact (finsum_eq_sum_of_fintype _).symm

/-- Pluck, retaining literal format of output tile. -/
@[implicit_reducible]
def groove (b : Comb K (A*S)) : Silk Arena2 (S → K) :=
  (x.offset H).join (Silk.atom 0 b.score id) fun c i s => ∑ a, c a * b.mat (a,s) i

theorem mk_groove (b : Comb K (A*S)) :
    mk (groove x H b) = ((mk x).offset H).pluck b := by
  rw [pluck, column, atom, offset, send_mk, pull, map_mk, mul_mk, close, map_mk]
  refine mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl) (fun i => ?_)
  ext s
  exact (finsum_eq_sum_of_fintype _).symm

end mirror

/-- Pair voucher as used in patterns. -/
@[implicit_reducible]
def leaflet {I : Type 1} [Field K] (C : Canvas I K)
    {D : Catalog Arena2} (d : Rack D) (H : ℝ)
    {A : Row I} (x : Stream K 1 A)
    (b : (i : I) → Comb K (A i * d.slot)) : Voucher C d :=
  ⟨Stream.pairTile d H x (fun i => (b i).spray), Cost.mk C.U (C.rentAt H x)⟩

theorem emits_leaflet {I : Type 1} [Field K] (C : Canvas I K)
    {D : Catalog Arena2} (d : Rack D) (H : ℝ)
    {A : Row I} (x : Stream K 1 A)
    (b : (i : I) → Comb K (A i * d.slot))
    (z : (i : I) → Signal K (A i)) (enc : ∀ i, Encodes (x i) (z i))
    (y : I → Tone K d.slot) (echo : ∀ i, (Tone.struck ((z i).offset H) (b i)).Echo (y i))
    (live : ∀ i, (y i).base.Live) :
    Emits (leaflet C d H x b) (fun i => (y i).air (C.price i)) := by
  choose f e g using enc
  rw [funext e]
  let r := C.rentAt H (A := A) (fun i => (f i).spit (A i))
  refine ⟨fun i => groove (f i) H (b i), r, rfl, .of_forall fun i => ?_⟩
  let t := Tone.struck ((mk (f i)).offset H) (b i)
  have h : t.Echo (y i) := (Tone.struck_echo ((g i).send _) _).trans (echo i)
  have : Dry (C.tariff i) := ⟨C.na i⟩
  have hr : r i = t.rent (C.price i) := by
    change _ = ((mk (f i)).offset H).cap.real (C.price i)
    rw [← mk_rent, real_mk]
    rfl
  change (mk (groove (f i) H (b i))).bonus (- r i) = (y i).air (C.price i)
  rw [mk_groove, hr, ← h.air (live i)]
  rfl

namespace Song

variable {B : Bench} (R : Run B) {book : Catalog Arena2} {d : Rack book}
variable (y : Song B d.slot)

theorem plays_of {P : Album B} (p : Pattern P d)
    (lim : Tendsto y.bill atTop (𝓝 p.fee))
    (x : (v : B.V) → Gear → (t : Time) → Signal (B.K v) (p.row t))
    (enc : ∀ v l t, Encodes (p.duo.left v l t) (x v l t))
    (echo : ∀ {J k}, 0 < J → 0 < k → ∀ v l t,
      (Tone.struck (((x v l t).dilate (k * J^5)).offset (J * (k * J^5)))
        ((p.reed t).map (Int.castRingHom _))).Echo (y.tone J k k l v t)) :
    y.Plays R p := by
  refine ⟨lim, ?_⟩
  intro J k hJ hk v l I T
  exact emits_leaflet T.cv d _ (T.left p.duo (k * J^5))
    (fun i => (p.reed (T.time i)).map (Int.castRingHom _))
    (fun i => (x v l (T.time i)).dilate (k * J^5))
    (fun i => (enc v l (T.time i)).dilate _)
    (fun i => y.tone J k k l v (T.time i))
    (fun i => echo hJ hk v l (T.time i))
    (fun i => ((y.motion hJ hk l v _ (T.cv.price i)).good k hk).live)

end Song

variable {book : Catalog Arena2} {d : Rack book}

section
variable (p : Park d)

@[implicit_reducible]
def idle (K : Type) [Field K] : Tone K d.slot :=
  Tone.struck (record K (wall p.H) p.row) (p.comb.map (Int.castRingHom K))

@[implicit_reducible]
def still (K : Type) [Field K] : Silk Arena2 (d → K) :=
  (Silk.atom (X := p.row) (wall p.H) 0 id).join (Silk.atom 0 p.comb.score id)
    (fun a i r => ↑(p.comb.mat (a,r) i))

theorem mk_still [Field K] : mk (still p K) = (idle p K).line := by
  simp only [idle, Tone.struck, pluck, record, pull, column, atom,
    map_mk, mul_mk, close]
  refine mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl) (fun i => ?_)
  funext r
  change (p.comb.mat (i.1,r) i.2 : K) =
    ∑ᶠ a : p.row, (if i.1 = a then (1 : K) else 0) * ↑(p.comb.mat (a,r) i.2)
  simp [finsum_eq_sum_of_fintype]

theorem idle_rent [Field K] {c : HeckeWeil.T.Tariff K} [Dry c] (P : HeckeWeil.T.Price Arena2 c) :
    (idle p K).rent P = p.rent :=
  real_eq P (by
    change (record K _ _).cap.cost P = _
    rw [cost_cap_record, wall.norm_map, Real.norm_eq_abs, abs_of_pos p.pos]
    rfl)

end

theorem Song.parks_of {B : Bench} (R : Run B) (y : Song B d.slot) (p : Park d)
    (free : y.bill = 0)
    (echo : ∀ {J k}, 0 < J → 0 < k → ∀ v l t,
      (idle p _).Echo (y.tone J k k l v t)) :
    y.Parks R p := by
  refine ⟨free, ?_⟩
  intro J k hJ hk v l I T
  refine ⟨fun _ => still p (B.K v), fun _ => p.rent, rfl, .of_forall fun i => ?_⟩
  have : Dry (T.cv.tariff i) := ⟨T.cv.na i⟩
  have h := (y.motion hJ hk l v _ (T.cv.price i)).good k hk
  exact Eq.trans (by dsimp only; rw [mk_still, Tone.air, idle_rent])
    ((echo hJ hk v l _).air (P := T.cv.price i) h.live)

end OAI.NumberTheory.BSD.C02.Rehearsal
