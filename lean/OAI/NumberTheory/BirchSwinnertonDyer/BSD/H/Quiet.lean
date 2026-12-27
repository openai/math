module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Prism.Mute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BandAlg.Proj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeskLens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Zoom.Zoom

/-!
# Muffled and quiet integer signals

A listener is muffled through k digits on x if all positive-band Witt
projections vanish modulo J + (p^k); quiet if they vanish modulo J.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H

open Font

variable {p : Nat.Primes}

theorem BandAlg.blur_scale (A : BandAlg (CPlus p)) :
    A.fontPrism.MuteScale p (blur p A) where
  stable _ _ h P U := map_mem_blur (A.fontProj P U) h
  anti _ _ := blur_anti
  zero := blur_zero
  step _ _ := p_mul_mem_blur
  thin k := by
    rw [blur_eq,pow_one]
    exact sup_le_sup_right thick_le_blur _

theorem BandAlg.stable_thick (A : BandAlg (CPlus p)) :
    A.fontPrism.Stable (thick p A) :=
  fun _ h P U => map_mem_thick (A.fontProj P U) h

namespace Listener

variable {A : BandAlg (CPlus p)} {D E : Type}
variable (m : Listener D A) (e : Axis)

def Muffled (k : ℕ) (x : D → ℤ) : Prop :=
  A.fontPrism.Mute e (blur p A k) (m.readZ x)

def Quiet (x : D → ℤ) : Prop :=
  A.fontPrism.Mute e (thick p A) (m.readZ x)

def Same (a b : D) : Prop :=
  ∀ x, m.Quiet e x → x a = x b

def NoMinus : Prop :=
  ∀ x, A.fontPrism.NoMinus e (m.readZ x)

variable {m e} {x y : D → ℤ} {k : ℕ}

theorem Quiet.muffled (h : m.Quiet e x) (k : ℕ) :
    m.Muffled e k x :=
  Prism.Mute.mono h thick_le_blur

theorem quiet_iff_forall :
    m.Quiet e x ↔ ∀ k, m.Muffled e k x :=
  ⟨Quiet.muffled,fun h B => mem_thick.mpr fun k => h k B⟩

theorem muffled_band (P : Page) :
    m.Muffled e k x ↔ ∀ B : Band, A.fontProj P (B.cell e) (m.readZ x) ∈ blur p A k :=
  Prism.mute_page ..

theorem quiet_band (P : Page) :
    m.Quiet e x ↔ ∀ B : Band, A.fontProj P (B.cell e) (m.readZ x) ∈ thick p A :=
  Prism.mute_page ..

theorem muffled_shell (P : Page) {a : ℝ} (ha : 0 < a) :
    m.Muffled e k x ↔
      A.fontProj P (.band e a (p*a)) (m.readZ x) ∈ blur p A k := by
  constructor
  · intro h
    exact (muffled_band P).mp h ⟨_, _, ha, lt_mul_of_one_lt_left ha (Ink.p_one_lt p)⟩
  · intro h
    apply Prism.Mute.of_shells (A.blur_scale.stable _) P (Ink.p_one_lt p) ha
    intro n
    have g := (phi_mem_blur n).mpr h
    rwa [A.phi_fontProj, m.phi_readZ] at g

theorem quiet_shell (P : Page) {a : ℝ} (ha : 0 < a) :
    m.Quiet e x ↔
      A.fontProj P (.band e a (p*a)) (m.readZ x) ∈ thick p A := by
  rw [quiet_iff_forall, mem_thick]
  exact forall_congr' fun _ => muffled_shell P ha


theorem noMinus_of
    (h : ∀ x : D → ℤ, A.pr.NoMinus e (m (fun i => x i))) :
    m.NoMinus e := by
  intro x b hb _
  rw [A.fontPrism_proj]
  apply ext_ghost
  intro j
  have hb' := mul_neg_of_pos_of_neg (Ink.pz_pos p j) hb
  rw [A.ghost_fontProj, map_zero, m.ghost_readZ, Cell.dilate_cut (Ink.pz_pos p j)]
  exact h x _ hb' hb'.ne

theorem quiet_zero_of {P : Page}
    (h : ∀ B : Band, A.pr.proj P (B.cell e) (m (fun i => x i)) = 0)
    (B : Band) :
    A.fontProj P (B.cell e) (m.readZ x) = 0 := by
  apply ext_ghost
  intro j
  have ht := Ink.pz_pos p j
  rw [A.ghost_fontProj, map_zero, m.ghost_readZ, Band.cell, Cell.dilate_band ht]
  exact h ⟨_, _, mul_pos ht B.pos, mul_lt_mul_of_pos_left B.lt ht⟩

theorem quiet_of_zero {P : Page}
    (h : ∀ B : Band, A.pr.proj P (B.cell e) (m (fun i => x i)) = 0) :
    m.Quiet e x :=
  (quiet_band P).mpr fun B => by rw [quiet_zero_of h]; exact zero_mem _

theorem quiet_comp (f : D → E) (x : E → ℤ) :
    (m.comp f).Quiet e x ↔ m.Quiet e (x ∘ f) := by
  rw [Quiet, Quiet, comp_readZ]
  rfl

theorem muffled_comp (f : D → E) (x : E → ℤ) :
    (m.comp f).Muffled e k x ↔ m.Muffled e k (x ∘ f) := by
  rw [Muffled, Muffled, comp_readZ]
  rfl

theorem NoMinus.comp (h : m.NoMinus e) (f : D → E) :
    (m.comp f).NoMinus e := by
  intro x
  rw [comp_readZ]
  exact h _

@[refl] theorem Same.refl (a : D) : m.Same e a a := fun _ _ => rfl
@[symm] theorem Same.symm {a b : D} (h : m.Same e a b) :
    m.Same e b a := fun _ g => (h _ g).symm
@[trans] theorem Same.trans {a b c : D}
    (h : m.Same e a b) (j : m.Same e b c) :
    m.Same e a c := fun _ g => (h _ g).trans (j _ g)

/-- The finite alphabet reduction package. -/
structure Tame (m : Listener D A) (e : Axis) (s : Set D) : Prop where
  noMinus : m.NoMinus e
  finite : s.Finite
  nonempty : s.Nonempty
  support : ∀ x y : D → ℤ, s.EqOn x y → m.readZ x = m.readZ y

variable {s : Set D}

namespace Tame

theorem muffled_iff (t : m.Tame e s) :
    m.Muffled e k x ↔ ∀ a ∈ s, ∀ b ∈ s, m.Same e a b →
      x a ≡ x b [ZMOD (p : ℕ)^k] := by
  classical
  have := t.finite.to_subtype
  have := t.nonempty.to_subtype
  obtain ⟨r,hr⟩ := Subtype.val_injective (p := fun x => x ∈ s) |>.hasLeftInverse
  let T := A.blur_scale.tuning e (m.comp r).readZ (t.noMinus.comp r)
  have agree (z : D → ℤ) :
      (m.comp r).readZ (fun a => z a) = m.readZ z := by
    rw [comp_readZ]
    exact t.support _ _ (fun a ha => congrArg z
      (congrArg Subtype.val (hr ⟨a,ha⟩)))
  have same (a b : s) : T.Same a b ↔ m.Same e a b := by
    constructor
    · intro h z hz
      have hz' : (m.comp r).Quiet e (fun i => z i) := by
        rw [Quiet,agree]
        exact hz
      exact T.quiet_iff.mp (quiet_iff_forall.mp hz') h
    · intro h
      let z := fun b => if T.Same a b then (1 : ℤ) else 0
      have hz : T.Quiet z := by
        apply T.quiet_iff.mpr
        intro i j g
        exact if_congr ⟨(·.trans g), (·.trans g.symm)⟩ rfl rfl
      have hz' : (m.comp r).Quiet e z := quiet_iff_forall.mpr hz
      have g := h _ ((quiet_comp ..).mp hz')
      simpa [hr a,hr b,z,Tuning.Same.refl,eq_comm] using g
  have tc : m.Muffled e k x ↔ (fun i => x i.val) ∈ T.ring k := by
    rw [Muffled, ← agree]
    rfl
  rw [tc,T.mem_iff]
  simp only [same,Subtype.forall]

theorem quiet_iff (t : m.Tame e s) :
    m.Quiet e x ↔ ∀ a ∈ s, ∀ b ∈ s, m.Same e a b → x a = x b := by
  refine ⟨fun h _ _ _ _ g => g x h,fun h =>
    quiet_iff_forall.mpr fun _ => t.muffled_iff.mpr ?_⟩
  intro a ha b hb g
  rw [h a ha b hb g]

theorem exists_code (t : m.Tame e s) :
    ∃ x : D → ℤ, ∃ k : ℕ, m.Quiet e x ∧
      ∀ a ∈ s, ∀ b ∈ s, x a ≡ x b [ZMOD (p : ℕ)^k] → m.Same e a b := by
  classical
  let S : Setoid s :=
    ⟨fun a b => m.Same e a b, ⟨fun _ => .refl _, Same.symm, Same.trans⟩⟩
  have := t.finite.to_subtype
  obtain ⟨x,k,c⟩ := Tuning.code (Quotient S) p
  refine ⟨fun a => if h : a ∈ s then x (Quotient.mk S ⟨a,h⟩) else 0,
    k, t.quiet_iff.mpr ?_, ?_⟩
  · intro a ha b hb g
    simp only [ha,hb,dite_true]
    exact congrArg x (Quotient.sound g)
  · intro a ha b hb g
    simp only [ha,hb,dite_true] at g
    exact Quotient.exact (c _ _ g)

end Tame
end Listener
end BSD.H



namespace BSD.H
open scoped RealInnerProductSpace

private theorem depth_small {p : Nat.Primes} {A : BandAlg (CPlus p)} {D : Type}
    {m : Listener D A} {x : D → ℤ} {k : ℕ} {S : Shell p}
    (h : m.Muffled S.axis k x) (P : Page) :
    ∃ t : ℝ, 0 < t ∧ ∀ q ∈ S.region,
      A.GDepth P q k (pitch (t • S.axis.val) q) (m.readZ x) := by
  let B : Band := ⟨S.a,S.b,S.pos,S.lt⟩
  obtain ⟨δ,hδ,g⟩ := (Listener.muffled_band P).mp h B
  refine ⟨δ / S.b, div_pos hδ S.pos_b, ?_⟩
  intro q hq
  rw [pitch_smul,pitch_axis]
  by_cases hneg : horizontal S.axis q ≤ 0
  · exact .nonpos (mul_nonpos_of_nonneg_of_nonpos (div_pos hδ S.pos_b).le hneg)
  rw [S.mem,abs_of_pos (lt_of_not_ge hneg)] at hq
  have le := (mul_le_mul_of_nonneg_left hq.2.le (div_pos hδ S.pos_b).le).trans_eq
    (div_mul_cancel₀ _ S.pos_b.ne')
  have mem : q ∈ B.cell S.axis := Band.mem_cell.mpr hq
  exact (BandAlg.GDepth.of mem g).mono le_rfl le

namespace Stock

variable {F : Type} [Field F] [NumberField F] [Places F]
    {A : Type} {X : Stock F A} {e : Axis} {v : FPlace F} {x : A → ℤ}

theorem tame_of_behind (b : X.Also (-e.val)) (v : FPlace F) :
    (X.mic v).Tame e X.values where
  noMinus := by
    apply Listener.noMinus_of
    intro y r hr hr0
    refine Witness.zero b (neg_pos.mpr hr) (fun q hq => ?_) _
    rw [map_neg,inner_neg_left]
    exact neg_le_neg ((Cell.mem_cut hr0).mp hq).le
  support y z h := by
    apply Font.ext_ghost
    intro j
    rw [Listener.ghost_readZ,Listener.ghost_readZ]
    exact X.mic_congr v (fun _ ha => by rw [h ha])
  finite := X.finite_values
  nonempty := X.nonempty_values

theorem Ready.tame (h : X.Ready e) (v : FPlace F) :
    (X.mic v).Tame e X.values :=
  tame_of_behind h.behind v


private theorem copy_muffled (u : Submean F) {k : ℕ}
    (h : (X.mic u.place).Muffled e k x) :
    ∃ t : ℝ, 0 < t ∧ u.lens.Range (X.reel u.place)
      (Reel.record (locs (fun _ => t • e.val))
        (fun i => (x (X.sym i) : ZMod ((u.place.p : ℕ)^k)))) 0 0 := by
  let S := Shell.std u.place.p e
  obtain ⟨t,ht,g⟩ := depth_small (S := S) h default
  refine ⟨t,ht,?_⟩
  have id : locs (fun _ : DeskIx => t • e.val) =
      locs (fun i => (0 : DeskIx → Base) i + t • e.val) := by simp
  rw [id]
  apply Copy.free (x := fun i => x (X.sym i)) (P := default)
    (c := 0) S (X.good u)
  · exact (X.held u.place).comp (fun a => (x a : ZMod ((u.place.p : ℕ)^k)))
  · filter_upwards [S.ae_region] with q hq
    rw [← Zoom.mic_readZ _ _ _ X.sym x]
    exact g q hq


private theorem exhaust_submean (r : X.Ready e) (u : Submean F)
    (h : ∀ a ∈ X.values, ∀ b ∈ X.values, (X.mic u.place).Same e a b → a = b) :
    X.entropy e.val = 0 := by
  obtain ⟨x,k,hx,c⟩ := (r.tame u.place).exists_code
  obtain ⟨t,ht,g⟩ := copy_muffled u (hx.muffled k)
  rw [Reel.record_congr (t := X.sym) (h := ?_)] at g
  · exact (mul_eq_zero.mp ((r.range_copy u ht.le).eq.symm.trans g.eq)).resolve_left ht.ne'
  · intro i j
    apply Iff.intro _ (fun e => by rw [e])
    intro e
    rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow] at e
    exact h _ (X.sym_mem _) _ (X.sym_mem _) (c _ (X.sym_mem _) _ (X.sym_mem _) e)

/-- Quiet signals exhaust ready entropy: if they collectively
determine the symbol, the entropy vanishes. -/
theorem Ready.exhaust (r : X.Ready e) (v : FPlace F)
    (h : ∀ a ∈ X.values, ∀ b ∈ X.values, (X.mic v).Same e a b → a = b) :
    X.entropy e.val = 0 :=
  exhaust_submean r (.full v) h

end Stock
end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
