module
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Motion
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Letters
public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Defs
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Size

/-!
# The torch for a binary gadget

A tag has two terms: rounded Gaussian reading on y, and on y + x·r
for orbit representative r. This gives invariance in orbit, and
stability using two motions. For the kick tests, first ignore rounding:
it's just the margin estimate comparing labels (or labels paired with z).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Gadget
open OAI.NumberTheory.ShaFiniteness Sheet NFlag OAI.NumberTheory.HeckeWeil.Information
open scoped Real

variable {p : Param} {G α β : Type}

def rep [AddCommGroup G] (r : p.Labels G) : p.Labels G :=
  Quotient.out (Quotient.mk (orbitRel p G) r)

theorem rep_rel [AddCommGroup G] (r : p.Labels G) : (orbitRel p G).r (rep r) r :=
  Quotient.exact (s := orbitRel p G) (Quotient.out_eq _)

theorem binary_fresh (p : Param) : Binary (Fresh p) := by
  rw [Binary, Nat.card_eq_fintype_card, ZMod.card, p.Pn_dyadic, ← pow_mul]
  exact ⟨_, rfl⟩

variable {W : Coh} [W.Metric] (g : Gadget W p G)

def z : g.book.Enc (Fresh p) := g.book.encode (binary_fresh _)

/-- Product encoding on packet and fresh letter. -/
abbrev word : g.book.Enc (Word p G) := g.pkt.prod g.z

variable [AddCommGroup G]

def tag (r : p.Labels G) : W.G.Back.NFlag :=
  (g.pkt.read Prod.snd).rnd (caps p) + (g.pkt.read (label r)).rnd (caps p)

def gen : W.G.Back.NFlag := (g.z.read id).rnd (caps p)

def torch : Torch W (p.Labels G) (Index p) G where
  tag r := g.tag (rep r)
  fresh := g.z.box
  gen := g.gen
  move i := g.word.arrow g.word (kick G (bits i))
  code r i := p.dotE (bits i) (rep r)

variable {g} {τ : ℝ}

theorem Good.logCard (h : g.Good τ) :
    Real.log (Nat.card G) = 400e6 * p.L := by
  rw [h.card, Nat.cast_pow, p.D_real, pow_mul, ← Param.P, Real.log_pow, Real.log_pow, p.log_P, Param.B]
  push_cast
  ring

variable [Coh.Book.Enc.Laws g.book]

variable [BackAPI]

section
omit [AddCommGroup G]

theorem caps_close (b : g.book.Enc α) {t : α → β}
    (ht : Uniform t) (hn : Real.log (Nat.card β) ≤ 400e6 * p.L) :
    (b.read t).d₂ ((b.read t).rnd (caps p)) ≤ 1 / p.P ^ 50000 := by
  apply caps_error p (by rw [b.host_read, W.rk_H]; exact b.register.pos)
    (b.law_read ht)
  rw [Real.coe_toNNReal']
  exact max_le hn (by money)

theorem read_rk (b : g.book.Enc α) (t : α → β) : 0 < (b.read t).host.rk := by
  rw [b.host_read, W.rk_H]
  exact b.register.pos

theorem gen_close (g : Gadget W p G) [Coh.Book.Enc.Laws g.book] :
    (g.z.read id).d₂ g.gen ≤ 1 / p.P ^ 50000 :=
  caps_close (g := g) g.z (uniform_id _) (by rw [logFresh]; money)

theorem gen_size (g : Gadget W p G) [Coh.Book.Enc.Laws g.book] :
    g.gen.size ∈ Set.Icc 1 p.L := by
  have u := g.z.host_read id
  have v : g.gen.host = W.H g.z.box := (host_rnd ..).trans u
  have w : (g.z.read id).size = √(4*p.L) := by
    calc
      _ = _ := g.z.size_read (uniform_id _)
      _ = _ := by rw [logFresh]
  constructor
  · have h := d₂_triangle (u.trans v.symm)
      (z := (W.H g.z.box).anchor 0) (by wt)
    rw [d₂_zero u, d₂_zero v, w] at h
    have := g.gen_close
    money
  · have h := d₂_triangle (v.trans u.symm)
      (z := (W.H g.z.box).anchor 0) (by wt)
    rw [d₂_zero u, d₂_zero v, w, d₂_comm (v.trans u.symm)] at h
    have := g.gen_close
    money

end

section Tags

variable [W.Strict] [W.TensorCompat] [Finite G] (h : g.Good τ)
include h

omit [Finite G] in
theorem Good.caps_motion (hτ : 1/p.L ≤ τ)
    (b : g.book.Enc α) {t : α → G} (ht : Uniform t) (f : G → G) :
    g.motion b ((p.L/2) • (b.read t).rnd (caps p)) (f ∘ t) ≤ 1.5 * τ :=
  h.motion_le hτ h.stable b ht f (by wt)
    ((caps_close (g := g) b ht h.logCard.le).trans (by money))

theorem Good.mark_tag (r : p.Labels G) : g.Mark g.pkt (g.tag r) :=
  (h.mark _ (uniform_snd _ _) _).add (h.mark _ (uniform_label r) _)

theorem Good.tag_motion (hτ : 1/p.L ≤ τ) (r : p.Labels G) :
    g.motion g.pkt ((p.L/2) • g.tag (rep r)) (fun w => p.dotPkt w r) ≤ 3*τ := by
  obtain ⟨e, he⟩ := rep_rel r
  have eq : (fun w => p.dotPkt w r) =
      fun w => -(e w.2) + e (label (rep r) w) := by
    funext w
    simp [label, Param.dotPkt, Param.dotX, Param.dotE, map_sum, map_zsmul, he]
  rwₒ [eq, tag, NFlag.smul_add]
  have y := uniform_snd p.Digits G
  have x := uniform_label (rep r)
  refine (Mark.split ((h.mark _ y _).smul _) ((h.mark _ x _).smul _)
    ((fun z => -(e z)) ∘ Prod.snd) (e ∘ label (rep r))).trans
      ((add_le_add (h.caps_motion hτ _ y _) (h.caps_motion hτ _ x _)).trans_eq (by ring))

theorem Good.tags (hτ : 1/p.L ≤ τ) (Z : Sector W (p.Labels G)) :
    (g.lodge Z).Tags p (3*τ) g.torch.tag where
  register := g.pkt.register
  test r := (h.mark_tag _).test
  invariant {r s} e := by
    have : rep r = rep s := congrArg Quotient.out (Quotient.sound (s := orbitRel p G) e)
    exact congrArg g.tag this
  mean r := by
    change (g.tag (rep r)).mean = 0
    rwₒ [tag, mean_add, mean_rnd _ (read_rk ..), mean_rnd _ (read_rk ..), add_zero]
  cap r := by
    have a := caps_in p (read_rk (g := g) g.pkt Prod.snd)
    have b := caps_in p (read_rk (g := g) g.pkt (label (rep r)))
    simpa only [← neg_add, add_halves] using! a.add b (by wt)
  fixed r s := (h.mark_tag _).fixed _
  motion := h.tag_motion hτ

end Tags

section Tests
variable [Finite G]

omit [AddCommGroup G] in
private theorem hits [Nonempty G] {t : Word p G → β} (ht : Uniform t)
    (hc : Real.log (Nat.card β) ≤ 1e9 * p.L)
    (i j : Equiv.Perm (Word p G)) (e : β ≃ β)
    (hy : ∀ a, (i a).1.2 = (j a).1.2)
    (he : ∀ a, Interior a.1.1 → t (i a) = e (t (j a)))
    {z : W.G.Back.NFlag} (hz : z.host = W.H g.word.box)
    (near : (g.word.read (fun a => a.1.2) + g.word.read t).d₂ z ≤ 1 / p.P^49000) :
    ((W.Harr (g.word.arrow g.word i)).act z).d₂
      ((W.Harr (g.word.arrow g.word j)).act z) ≤ 1 / p.P^12000 := by
  let m : Word p G → G := fun a => a.1.2
  have hm : Uniform m := (uniform_snd _ _).comp (uniform_fst _ _)
  have h : m ∘ i = m ∘ j := funext hy
  let x := g.word.read m + g.word.read t
  have hx : x.host = W.H g.word.box := by unfold x; wt
  have iso (k) : (W.Harr (g.word.arrow g.word k)).Iso := by wt
  have hp : prob (fun a => t (i a) ≠ e (t (j a))) ≤ 1 / p.P ^ 59000 :=
    prob_edge_le ((uniform_fst _ _).comp (uniform_fst _ _))
      (fun a ha => not_not.mpr (he a ha))
  refine (d₂_triangle (y := (W.Harr (g.word.arrow g.word i)).act x) (by wt) (by wt)).trans ?_
  refine (add_le_add le_rfl
    (d₂_triangle (y := (W.Harr (g.word.arrow g.word j)).act x) (by wt) (by wt))).trans ?_
  rwₒ [(iso i).push.d₂, (iso j).push.d₂, d₂_comm]
  refine (add_le_add near (add_le_add (show _ ≤ 1 / p.P^13000 from ?_) near)).trans (by money)
  unfold x
  rwₒ [(iso i).push.add, (iso j).push.add,
    g.word.act_read _ _ hm, g.word.act_read _ _ ht,
    g.word.act_read _ _ hm, g.word.act_read _ _ ht, h]
  refine (d₂_add (by wt) (by wt) (by wt)).trans ?_
  have ti : Uniform (t ∘ i) := ht.comp (uniform_equiv i)
  have tj : Uniform (t ∘ j) := ht.comp (uniform_equiv j)
  rw [d₂_self, zero_add, ← g.word.read_map tj e]
  refine (g.word.d₂_le ti ((uniform_equiv e).comp tj)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) (by norm_num))
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hp)) (Real.sqrt_nonneg _) (by money)).trans (by money)

theorem Good.near (h : g.Good τ) (r : p.Labels G)
    {t : Word p G → β} {x z : W.G.Back.NFlag}
    (eq : g.word.read t = g.pkt.read (label r) * x)
    (hx : x.host = W.H g.z.box) (hz : z.host = W.H g.z.box)
    (d : x.d₂ z ≤ 1 / p.P^50000) :
    (g.word.read (fun a => a.1.2) + g.word.read t).d₂ (g.tag r * z) ≤ 1 / p.P^49000 := by
  have a := caps_close (g := g) g.pkt (uniform_snd _ _) h.logCard.le
  have b := caps_close (g := g) g.pkt (uniform_label r) h.logCard.le
  have ht : (g.tag r).host = W.H g.pkt.box := by unfold tag; wt
  have hr : 0 < x.host.rk := by rw [hx, W.rk_H]; exact g.z.register.pos
  have hs : 0 < (g.tag r).host.rk := by rw [ht, W.rk_H]; exact g.pkt.register.pos
  rwₒ [eq, g.pkt.read_fst g.z (uniform_snd _ _), ← hx, rr_add_mul]
  refine (d₂_triangle (y := g.tag r * x) (by wt) (by wt)).trans ?_
  rwₒ [d₂_mul_right _ hr, d₂_mul_left hs, tag]
  refine (add_le_add ((d₂_add (by wt) (by wt) (by wt)).trans (add_le_add a b)) d).trans
    (by money)

variable [W.Strict]

theorem Good.coherence (h : g.Good τ) (r : p.Labels G) (i j : Index p)
    (eq : p.dotE (bits i) r = p.dotE (bits j) r) :
    let y := (g.tag r).rr (W.H g.z.box)
    ((g.torch.hit i).act y).d₂ ((g.torch.hit j).act y) ≤ 1 / p.P^12000 := by
  dsimp only
  rw [rr_eq]
  refine hits (g := g) ((uniform_label r).comp (uniform_fst _ (Fresh p)))
    (by rw [h.logCard]; money)
    (kick G (bits i)) (kick G (bits j)) (Equiv.refl G) (fun _ => rfl) ?_
    (by unfold tag; wt) ?_
  · intro a ha
    dsimp
    rw [kick_label _ _ ha, kick_label _ _ ha, eq]
  · refine h.near r ((g.pkt.read_fst g.z (uniform_label r)).trans (rr_eq ..))
      (by wt) (by wt) ?_
    rw [d₂_self]
    money

theorem Good.kick_motion (h : g.Good τ) (r : p.Labels G) (i : Index p) :
    let y := g.tag r * g.gen
    ((g.torch.hit i).act y).d₂ y ≤ 1 / p.P^12000 := by
  have u := uniform_label r
  have v : Uniform (@id (Fresh p)) := uniform_id _
  have k : Real.log (Nat.card (G × Fresh p)) ≤ 1e9 * p.L := by
    rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, h.logCard, logFresh]
    · money
    · exact_mod_cast Nat.card_pos.ne'
    · exact_mod_cast Nat.card_pos.ne'
  have hz : (g.tag r * g.gen).host = W.H g.word.box := by unfold tag gen; wt
  have e := hits (g := g) (t := joint r) (u.prod v) k
    (kick G (bits i)) (Equiv.refl _) (shearZ p _) (fun _ => rfl)
    (fun _ ha => kick_joint r i ha) hz
    (h.near r (g.pkt.read_prod g.z u v) (by wt) (by unfold gen; wt) g.gen_close)
  rw [g.word.arrow_refl, W.Harr_id, Arr.act_id hz] at e
  exact e

end Tests

theorem Good.torch_good [W.Strict] [W.TensorCompat] [Fintype G]
    (h : g.Good τ) (hτ : 1/p.L ≤ τ) (Z : Sector W (p.Labels G)) :
    g.torch.Good (g.lodge Z) p (3*τ) where
  tags := h.tags hτ Z
  register := g.z.register
  test := (g.z.freeF_read (uniform_id _)).rnd _
  mean := mean_rnd _ (read_rk ..)
  size := g.gen_size
  on _ := g.word.arrow_on _ _
  iso _ := g.word.arrow_iso _ _
  card := logIndex p
  codes := by rw [← Nat.card_eq_fintype_card, h.logCard]; money
  motion r := h.kick_motion (rep r)
  coh r := h.coherence (rep r)

end OAI.NumberTheory.BSD.RADCOM.C14.Gadget
