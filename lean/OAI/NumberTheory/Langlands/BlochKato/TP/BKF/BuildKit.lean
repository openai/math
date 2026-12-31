module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Transition

/-!
## BKF kit from frame

No transport yet; construct the kit data and verify basis and
decoding laws. Decoders lift the exact read matrices modulo jets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Packet
variable (V : Packet S ι)

def Shade : Type := Set.range V.P

instance : Fintype V.Shade := V.smooth.range_finite.fintype

namespace Shade
variable {V}

def pick (a : V.Shade) : Gp p := a.property.choose

def cell (a : V.Shade) : Clopens (Gp p) :=
  ⟨_, V.smooth.isClopen_fiber a.val⟩

lemma match_pick {a : V.Shade} {g} (h : g ∈ a.cell) : V.P g = V.P a.pick :=
  h.trans a.property.choose_spec.symm
end Shade

def palette := (Set.finite_range (fun a : V.Shade => a.cell)).toFinset

lemma cell_mem (a : V.Shade) : a.cell ∈ V.palette :=
  (Set.Finite.mem_toFinset _).mpr ⟨a, rfl⟩

lemma partition (g) : ∃! a : V.Shade, g ∈ a.cell :=
  ⟨⟨_, g, rfl⟩, rfl, fun _ h => Subtype.ext h.symm⟩

end Packet

namespace Surface
variable (S : Surface p) (f : ℤ) (w : ℕ)

def encode (x : S.O) : AQ p := by
  classical
  exact if x = 0 then 0 else if x = 1 then 1 else ((S.touch_jet f w).approx x).choose

lemma encode_zero : S.encode f w 0 = 0 := by simp [encode]
lemma encode_one : S.encode f w 1 = 1 := by simp [encode]

omit [Fintype ι] [DecidableEq ι] in
lemma encoded {κ : Type} (A : Matrix ι κ S.O) :
    CongMat (S.edge f (xi p f ^ w)) ((A.map (S.encode f w)).map (S.edge f)) A := by
  refine (CongMat.of_entry (fun i j => ?_)).symm
  simp only [Matrix.map_apply, encode]
  split
  · rename_i h; simp [h]
  split
  · rename_i h; simp [h]
  · exact ((S.touch_jet f w).approx _).choose_spec

end Surface

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

def kit : Kit p ι where
  ρ := V.ρ
  wt := V.wt
  n := s.n
  w := s.w
  up := F.up
  dn := F.dn
  decode f i := (F.read f i).map (S.encode f s.w)
  colors := V.palette
  spotless := V.Clear

lemma decode_spec (f i) :
    CongMat (S.edge f (xi p f ^ s.w)) ((F.kit.decode f i).map (S.edge f)) (F.read f i) :=
  S.encoded ..

lemma diag_spec (f) : (F.kit.diag f).map (S.edge f) = s.diag := by
  change (Matrix.diagonal (fun k => xi p f ^ s.weight k)).map _=_
  simp only [mmap_diag, map_pow, S.edge_xi, Size.diag]

lemma decode_invertible (hf : ↑f < i) :
    ∃ D, CongMat (xi p f ^ s.w) (F.kit.decode f i * D) 1 ∧ CongMat (xi p f ^ s.w) (D * F.kit.decode f i) 1 := by
  obtain ⟨D, h⟩ := (S.touch_jet f s.w).mat (back (F.read f i))
  refine ⟨D, (S.touch_jet f s.w).congr ?_, (S.touch_jet f s.w).congr ?_⟩
  · rw [Matrix.map_mul, mmap_one, ← mul_back (F.read_unit hf)]
    exact (F.decode_spec ..).mul h.symm
  · rw [Matrix.map_mul, mmap_one, ← back_mul (F.read_unit hf)]
    exact h.symm.mul (F.decode_spec ..)

variable (P : S.Sees)
include P

lemma basic : F.kit.Basic :=
  ⟨V.continuous, s.le, s.lower, s.upper, F.up_self, F.up_comp P, F.dn_self, F.dn_comp P, F.up_dn P, F.dn_up P,
    F.phi_up P, F.phi_dn P⟩

lemma decodes : F.kit.Decodes where
  invertible hf := F.decode_invertible hf
  compat {f i j} hf le := by
    apply (S.touch_jet f s.w).congr
    rw [Matrix.map_mul, mmap_smul, map_pow _ (incQ p (jump p i j))]
    apply ((F.decode_spec ..).mul .refl).trans
    change CongMat _ (F.read f j * (F.up i j).map (S.leg f)) _
    rw [F.read_up P hf le]
    exact (F.decode_spec ..).symm.smul _
  step {f i j} lo hi := by
    obtain ⟨A, au, a⟩ := F.step P lo hi
    have t := S.touch_jet f s.w
    have h : CongMat (S.edge f (xi p f ^ s.w))
        ((F.kit.decode f j * (F.kit.up i j).map (incQ p)).map (S.edge f)) (s.diag * A) := by
      rw [Matrix.map_mul, ← a]
      exact (F.decode_spec ..).mul .refl
    constructor
    · obtain ⟨D, d⟩ := t.mat A
      refine ⟨D, t.congr (h.trans ?_)⟩
      rw [Matrix.map_mul, F.diag_spec]
      exact CongMat.refl.mul d
    · obtain ⟨D, d⟩ := t.mat (back A)
      refine ⟨D, t.congr ?_⟩
      rw [Matrix.map_mul, F.diag_spec]
      simpa only [mul_assoc, mul_back au, mul_one] using h.mul d.symm
  covariant {f i} k _:= by
    apply (S.touch_jet (f + k) s.w).congr
    apply CongMat.trans _ (F.decode_spec ..).symm
    have he : ((F.kit.decode f i).map (phiQ p k)).map (S.edge (f + k)) =
        (F.kit.decode f i).map (S.edge f) :=
      Matrix.ext fun _ _ => S.edge_shift ..
    rw [he, F.read_shift]
    simpa only [map_pow, S.edge_xi] using F.decode_spec f i

end Packet.Frame

lemma Packet.Tate.tate {V : Packet S ι} (h : V.Tate) (P : S.Sees) :
    h.frame.kit.Tate :=
  ⟨h.ρ, h.wt, rfl, rfl, h.up P, h.clear⟩

open Matrix (fromBlocks)

section
variable {α β R T : Type*} [CommRing R] [CommRing T]

def Fringe (X : Sq (α ⊕ β) R) (A : Sq α R) (D : Sq β R) :=
  ∃ B, X = fromBlocks A B 0 D

namespace Fringe
variable {X Y : Sq (α ⊕ β) R} {A B : Sq α R} {D E : Sq β R}

lemma mul [Fintype α] [Fintype β] (h : Fringe X A D) (k : Fringe Y B E) :
    Fringe (X * Y) (A * B) (D * E) := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact ⟨_, rfl⟩

lemma transform (h : Fringe X A D) (f : R→T) (z : f 0 = 0) :
    Fringe (X.map f) (A.map f) (D.map f) := by
  obtain ⟨_, rfl⟩ := h
  rw [Matrix.fromBlocks_map, Matrix.map_zero _ z]
  exact ⟨_, rfl⟩

lemma map (h : Fringe X A D) {F : Type*} [FunLike F R T] [RingHomClass F R T] (f : F) :
    Fringe (X.map f) (A.map f) (D.map f) := h.transform _ (map_zero f)

lemma trim (a : R) (ha : IsRegular a) (h : Fringe X A (a • D)) :
    Fringe (strip a X) (strip a A) D := by
  have z : part a 0 = 0 := ha.left ((part_spec (dvd_zero a)).symm.trans (mul_zero _).symm)
  rw [← strip_smul ha D]
  exact h.transform _ z
end Fringe
end

namespace Packet.Frame.Bigger

omit [Fintype ι] in
lemma ray_big {κ : Type} [DecidableEq κ]
    {X : Sq (ι ⊕ κ) (AinfC p)} {A : Sq ι (AinfC p)} {n : ℕ}
    (h : Fringe X A (μ p ^ n • 1)) (i) :
    Fringe (ray X i) (ray A i) (δ p i ^ n • 1) := by
  induction i using WithBot.recBotCoe with
  | bot =>
    rw [δ_bot, one_pow, one_smul]; exact ⟨0, Matrix.fromBlocks_one.symm⟩
  | coe i =>
    simpa only [mmap_smul, map_pow, mmap_one, phi_start] using! h.map (phi p (i - 1))

variable {V : Packet S ι} {s : V.Size} {F : Frame s} {b : V.Column} {G : Frame (s.over b)} (h : F.Bigger G)
include h

lemma inlet (i) : Fringe (G.inlet i) (F.inlet i) (δ p i ^ s.n • 1) := ray_big h.U _
lemma outlet (i) : Fringe (G.outlet i) (F.outlet i) (δ p i ^ s.m • 1) := ray_big h.D _

variable {i j : Cut} {f : ℤ}

lemma up (le : i ≤ j) : Fringe (G.up i j) (F.up i j) (jump p i j ^ s.n • 1) := by
  refine Fringe.trim _ ((regδ p i).pow s.w) ?_
  convert (h.inlet j).mul (h.outlet i) using 1
  rw [Matrix.mul_smul, mul_one, ← δ_mul_jump _ le, mul_pow, mul_smul,
    ← mul_smul (_ ^ s.m), ← pow_add, s.mn]
  rfl

lemma dn (le : i ≤ j) : Fringe (G.dn i j) (F.dn i j) (jump p i j ^ s.m • 1) := by
  refine Fringe.trim _ ((regδ p i).pow s.w) ?_
  convert (h.inlet i).mul (h.outlet j) using 1
  rw [Matrix.smul_mul, one_mul, ← δ_mul_jump _ le, mul_pow, mul_smul,
    ← mul_smul (_ ^ s.n), ← pow_add, s.nm]
  rfl

lemma read (hf : ↑f < i) : Fringe (G.read f i) (F.read f i) 1 := by
  refine Fringe.trim _ ((S.d_reg i f).pow s.w) ?_
  have hm : Fringe ((s.over b).M i f) (s.M i f) (S.d i f ^ s.n • 1) :=
    ⟨_, s.M_over b hf⟩
  convert hm.mul ((h.outlet i).map (S.leg f)) using 1
  rw [mmap_smul, mmap_one, map_pow, Matrix.smul_mul, one_mul, ← mul_smul,
    show S.leg f (δ p i) = S.d i f from rfl, ← pow_add, s.nm]
  rfl

lemma decode (hf : ↑f < i) : Fringe (G.kit.decode f i) (F.kit.decode f i) 1 := by
  have t := (h.read hf).transform (S.encode f s.w) (S.encode_zero ..)
  rwa [Matrix.map_one _ (S.encode_zero ..) (S.encode_one ..)] at t

end Packet.Frame.Bigger
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
