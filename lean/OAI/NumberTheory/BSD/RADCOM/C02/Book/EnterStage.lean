module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Create
public import OAI.NumberTheory.HeckeWeil.AR.ProductDispl
import OAI.NumberTheory.HeckeWeil.G.RelativeRoot
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Repeat
import OAI.NumberTheory.HeckeWeil.AR.Flat
import OAI.NumberTheory.HeckeWeil.G.WebConvolution
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Info
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Wire
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.PowerZip

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.BookData

open OAI.NumberTheory.HeckeWeil Ent AR G ProbabilityTheory Information

/-! ## Recoding the powers -/

namespace PowerGate

open G.Frame

variable {F G : G.Frame} (r : Recode F G) (A : F)

def act {n} (g : powReg A n ⟶ᵍ powReg A n) :
    powReg (r A) n ⟶ᵍ powReg (r A) n :=
  r.powerZip A n ≫ᵍ r.map g ≫ᵍ (r.powerZip A n)⁻¹ᵍ

lemma refl (n) : act r A (F.id (powReg A n)) = G.id _ := by
  rw [act, Recode.map_id, id_seq, seq_inv]

lemma seq {n} (g g' : powReg A n ⟶ᵍ powReg A n) :
    act r A (g ≫ᵍ g') = act r A g ≫ᵍ act r A g' := by
  unfold act
  rw [Recode.map_seq]
  chase_gate

variable {n m k : ℕ}

lemma par (h : n + m = k) (g : powReg A n ⟶ᵍ powReg A n) (f : powReg A m ⟶ᵍ powReg A m) :
    act r A ((powGlue A _ _ _ h)⁻¹ᵍ ≫ᵍ g ⊠ᵍ f ≫ᵍ powGlue A _ _ _ h) =
      (powGlue (r A) _ _ _ h)⁻¹ᵍ ≫ᵍ act r A g ⊠ᵍ act r A f ≫ᵍ powGlue (r A) _ _ _ h := by
  unfold act
  apply (seq_cancel_left (powGlue (r A) _ _ _ h) _ _).mp
  chase_gate [Recode.map_powGlue]

lemma swap (h : n + m = k) (h' : m + n = k) :
    act r A ((powGlue A _ _ _ h)⁻¹ᵍ ≫ᵍ F.swap _ _ ≫ᵍ powGlue A _ _ _ h') =
      (powGlue (r A) _ _ _ h)⁻¹ᵍ ≫ᵍ G.swap _ _ ≫ᵍ powGlue (r A) _ _ _ h' := by
  unfold act
  apply (seq_cancel_left (powGlue (r A) _ _ _ h) _ _).mp
  chase_gate [Recode.map_powGlue]

end PowerGate

/-! ## Labeling powers -/

abbrev src : Ent.frame .single := Reg.make (Wire 1)
abbrev deck (n : ℕ) : Reg .single := powReg src n

variable {n m k : ℕ}

def label : (n : ℕ) → deck n () ≃ Wire n
  | 0 => Equiv.ofUnique Unit (Wire 0)
  | n+1 => ((Equiv.refl (Wire 1)).prodCongr (label n)).trans
      (Wire.zip (Nat.add_comm 1 n))

lemma label_glue (h : n + m = k) (x : deck n ()) (y : deck m ()) :
    label k ((powGlue src _ _ _ h).down () (x,y)) =
      Wire.zip h (label n x,label m y) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    rw [Wire.zip_left]
    rfl
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have h' : n + m = k := by omega
    change Wire.zip (Nat.add_comm 1 k) (x.1,
      label k ((powGlue src _ _ _ h').down () (x.2,y))) = _
    rw [ih]
    exact (Wire.zip_assoc (Nat.add_comm 1 n) h' h (Nat.add_comm 1 k)
      x.1 (label n x.2) (label m y)).symm

def localGate (g : Equiv.Perm (Wire n)) : powReg src n ⟶ᵍ powReg src n :=
  ⟨fun _ => (label n).trans (g.trans (label n).symm)⟩

lemma label_localGate (g : Equiv.Perm (Wire n)) (x : deck n ()) :
    label n ((localGate g).down () x) = g (label n x) :=
  (label n).apply_symm_apply _

lemma label_ext {A : Ent.frame .single} {p q : A ⟶ᵍ powReg src n}
    (h : ∀ x, label n (p.down () x) = label n (q.down () x)) : p = q := by
  apply ULift.ext
  apply Gate.ext
  rintro ⟨⟩ x
  exact (label n).injective (h x)

lemma local_refl :
    localGate (Equiv.refl (Wire n)) = (Ent.frame .single).id (powReg src n) :=
  label_ext fun x => label_localGate (Equiv.refl (Wire n)) x

lemma local_seq (g f : Equiv.Perm (Wire n)) :
    localGate (g.trans f) = localGate g ≫ᵍ localGate f := by
  refine label_ext fun x => ?_
  change _ = label n ((localGate f).down () ((localGate g).down () x))
  rw [label_localGate, label_localGate, label_localGate]
  rfl

lemma local_par (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    localGate (Wire.par h g f) =
      (powGlue src _ _ _ h)⁻¹ᵍ ≫ᵍ localGate g ⊠ᵍ localGate f ≫ᵍ powGlue src _ _ _ h := by
  apply (G.Frame.seq_eq_iff_inv ..).mp
  apply label_ext
  rintro ⟨x,y⟩
  change label k ((localGate _).down () ((powGlue src _ _ _ h).down () (x,y))) =
    label k ((powGlue src _ _ _ h).down ()
      ((localGate g).down () x,(localGate f).down () y))
  rw [label_localGate, label_glue, Wire.par_zip, label_glue,
    label_localGate, label_localGate]

lemma local_swap (h : n + m = k) (h' : m + n = k) :
    localGate (Wire.swap h h') =
      (powGlue src _ _ _ h)⁻¹ᵍ ≫ᵍ (Ent.frame .single).swap _ _ ≫ᵍ powGlue src _ _ _ h' := by
  apply (G.Frame.seq_eq_iff_inv ..).mp
  apply label_ext
  rintro ⟨x,y⟩
  change label k ((localGate _).down () ((powGlue src _ _ _ h).down () (x,y))) =
    label k ((powGlue src _ _ _ h').down () (y,x))
  rw [label_localGate, label_glue, Wire.swap_zip, label_glue]

/-! ## Reading tags -/

namespace Entrance

variable {P : Type} {ν : P → ℝ} {T : Stage ν} (w : Entrance .single T)

lemma freeOpp {A : Reg .single} {α : Type} {f : A () → α} (hf : Uniform f) :
    T.h (w.site (tag w.geo A f)) = 0 ∧
    ∃ y : w.geo A, T.h (w.site y) = 0 ∧ size y ^ 2 = Real.log (Nat.card α) ∧
      cadd (tag w.geo A f) y = 0 := by
  obtain ⟨C,g,hg⟩ := coords hf
  have free (x : w.geo A) (t : ℝ) (hx : g.act x = anchor t ⊗ₑ 0) :
      T.h (w.site x) = 0 := by
    rw [← T.isHeight.h_act (w.r.map g.up), ← w.site.act, hx,
      w.site.tensor, T.isHeight.h_act, T.isHeight.h_ten, ← anchor_zero, w.free, w.free, add_zero]
  have hx := act_tag w.geo g hg
  let y := g.symm.act (anch w.geo _ (-1) ⊗ₑ 0)
  have hy : g.act y = anchor (-1) ⊗ₑ 0 := g.act_symm_act _
  refine ⟨free _ _ hx, y, free _ _ hy, ?_, ?_⟩
  · rw [← g.size_act, hy, size_sq_tensor, size_sq_anchor, w.geo.rate_eq,
      Reg.rate_single, size_zero]
    change Real.log (Nat.card α) * _ + _ = _
    ring
  · apply g.act_injective
    rw [g.act_cadd, g.act_zero, hx, hy, cadd_tensor, cadd_anchor, shift_anchor,
      add_neg_cancel, anchor_zero, cadd_zero, tensor_zero]

def send (n : ℕ) (x : w.geo (deck n)) : T.X (powReg (w.r src) n) :=
  (w.r.powerZip src n)⁻¹ᵍ ▷ᵍ w.site x

lemma send_zero : w.send n 0 = 0 := by rw [send, w.site.zero, Web.act_zero]

lemma send_dist (x y : w.geo (deck n)) :
    dist (w.send n x) (w.send n y) = dist x y := by
  rw [send, send, Web.dist_act, w.site.dist]

lemma send_cadd (x y : w.geo (deck n)) :
    w.send n (cadd x y) = cadd (w.send n x) (w.send n y) :=
  similarity_cadd (c := 1) w.send_zero (fun _ _ => by rw [w.send_dist, one_mul]) x y

lemma send_height (x : w.geo (deck n)) :
    T.h (w.send n x) = T.h (w.site x) := T.isHeight.h_act ..

lemma send_gate (p : powReg src n ⟶ᵍ powReg src n) (x : w.geo (deck n)) :
    w.send n (p.down.act x) = PowerGate.act w.r src p ▷ᵍ w.send n x := by
  rw [send, send, w.site.act, PowerGate.act, Web.act_seq, Web.act_seq, Web.act_inv]

lemma send_tensor (h : n + m = k) (x : w.geo (deck n)) (y : w.geo (deck m)) :
    w.send k ((powGlue src _ _ _ h).down.act (x ⊗ₑ y)) =
      powGlue _ _ _ _ h ▷ᵍ (w.send n x ⊗ᵍ w.send m y) := by
  rw [send, send, send, w.site.act, w.site.tensor]
  have e : (powGlue src _ _ _ h).down.up = powGlue src _ _ _ h := rfl
  rw [e, Recode.map_powGlue, Web.act_seq, Web.inv_act, Web.act_seq,
    Web.act_seq, Web.inv_act]
  simp

lemma pad_tag (h : n + m = k) {α : Type} {f : Wire n → α} (hf : Uniform f) :
    tag w.geo (deck k) (Wire.pad h f ∘ label k) =
    (powGlue src _ _ _ h).down.act (tag w.geo (deck n) (f ∘ label n) ⊗ₑ 0) := by
  have hu : Uniform (f ∘ label n) := hf.comp (uniform_equiv _)
  rw [← tag_left w.geo hu]
  symm
  refine tag_push w.geo (hu.comp (uniform_fst _ _)) _ _ ?_
  rintro ⟨x,y⟩
  rw [Function.comp_apply, label_glue, Wire.pad_zip]
  rfl

lemma perm_tag (g : Equiv.Perm (Wire n)) {α : Type} {f : Wire n → α} (hf : Uniform f) :
    (localGate g).down.act (tag w.geo (deck n) ((f ∘ g) ∘ label n)) =
      tag w.geo (deck n) (f ∘ label n) := by
  refine tag_push w.geo ((hf.comp (uniform_equiv g)).comp (uniform_equiv _)) _ _ ?_
  intro a
  rw [Function.comp_apply, label_localGate]

variable [DisplAPI.{1}] [StrikeAPI]

lemma send_normal (x y : w.geo (deck n)) :
    displ (w.send n x) (w.send n y) = gaussianReal 0 (dist x y ^ 2).toNNReal := by
  rw [send, send, act_displ, w.normal]

lemma send_law {α : Type} (x : w.geo (deck n))
    (h : size x ^ 2 = Real.log (Nat.card α)) :
    displ 0 (w.send n x) = readLaw α := by
  rw [← w.send_zero, w.send_normal, readLaw, ← h, size, dist_comm]

def page (n : ℕ) : Page (Wire n) (T.X (powReg (w.r src) n)) (fun x => T.h x = 0) where
  read f := w.send n (tag w.geo (deck n) (f ∘ label n))
  read_map hf e :=
    congrArg _ (tag_map w.geo (hf.comp (uniform_equiv (label n))) e)
  read_joint {α β f g} h := by
    rw [← w.send_cadd]
    exact congrArg _ (cadd_tag_pair (f := f ∘ label n) (w := g ∘ label n)
      w.geo (h.comp (uniform_equiv _))).symm
  read_ok hf := by
    rw [w.send_height]
    exact (w.freeOpp (hf.comp (uniform_equiv _))).1
  displ_zero hf := w.send_law _ (size_sq_tag w.geo (hf.comp (uniform_equiv _)))
  opp hf := by
    obtain ⟨y,hy,hs,h⟩ := (w.freeOpp (A := deck n) (hf.comp (uniform_equiv (label n)))).2
    refine ⟨w.send n y, (w.send_height _).trans hy, w.send_law _ hs, ?_⟩
    rw [← w.send_cadd, Function.comp_def, h, w.send_zero]
  displ_read _ _ := by rw [w.send_dist, w.send_normal]
  dist_le_info {α} _ {f g} hf hg := by
    have hu := uniform_equiv (label n)
    rw [w.send_dist, ← hu.info_comp (fun a => f a - g a)]
    exact tag_close w.geo (deck n) (hf.comp hu) (hg.comp hu)

def pages : T.Pages where
  bit := w.r src
  perm g := PowerGate.act w.r src (localGate g)
  perm_refl n := by rw [local_refl, PowerGate.refl]
  perm_trans g f := by rw [local_seq, PowerGate.seq]
  perm_par h g f := by rw [local_par, PowerGate.par]
  perm_swap h h' := by rw [local_swap, PowerGate.swap]
  page := w.page
  perm_read g _ hf := by
    simp only [page]
    rw [← w.send_gate, w.perm_tag g hf]
  read_pad h _ hf := by
    simp only [page]
    rw [w.pad_tag h hf, w.send_tensor, w.send_zero]

include w in
lemma paged : T.Paged := by
  exact ⟨w.pages⟩

end Entrance

/-! ## Entrance from a Gaussian lift -/

variable {P : Type} {ν : P → ℝ} {T : Stage ν} {s : Scale} {S : Sys s ν}
  [StrikeAPI] [DisplAPI.{1}]

lemma centered {A : T.F} {x : T.X A} (h : Normal x) : Center x := by
  have h' := @displ_mean _ inferInstance _ 0 x
  rw [h.displ_eq, gauss, integral_id_gaussianReal, len_zero, sub_zero] at h'
  exact center_iff_len.mpr h'.symm

variable [ProductDisplAPI.{1}]

def hosted (lift : C02.GaussianLift S T) : Entrance s T where
  geo := S.G
  r := lift.r
  site := lift.gen
  free A t := (lift.height_eq _).trans ((S.good A).anchor t)
  normal {A} x y := by
    rw [← lift.gen.dist]
    apply displ_unique (gauss_int _)
    change RelativeGaussian _ _
    apply relative_of_roots
    intro n hn
    obtain ⟨_,g,h⟩ := lift.refines A n hn
    obtain ⟨_,hx,he⟩ := h x
    obtain ⟨_,hy,hf⟩ := h y
    exact ⟨_,g,_,_,centered hx,centered hy,hx.both_le hy,he,hf⟩

end OAI.NumberTheory.BSD.RADCOM.BookData

namespace OAI.NumberTheory.BSD.RADCOM.BookData
open OAI.NumberTheory.HeckeWeil.AR

public theorem creation [StrikeAPI] [DisplAPI.{1}] [ProductDisplAPI.{1}] :
    Creation where
  paged n h _ _ _ _ lift := by
    obtain ⟨w⟩ := single n h (hosted lift)
    exact w.paged

end OAI.NumberTheory.BSD.RADCOM.BookData
