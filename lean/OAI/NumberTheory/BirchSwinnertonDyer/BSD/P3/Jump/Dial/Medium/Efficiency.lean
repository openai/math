module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Braid

/-! # Efficient interpolation from slices

See `efficient`. We give the efficient interpolation argument
via Graph prism and remainder in L^p−L. There is an input aperture
condition — e.g. through a quarter of each aperture on each axis.
This allows matching interpolation on arbitrarily large fixed boxes
when the auxiliary tracks are chosen wide enough.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

namespace Dial.Medium

variable {D : Dial p} {z : Ori} (m : D.Medium z)

variable (g : Stroke p) {a d t B : ℝ}

/-- Preprojection to T degree t and total degree B. -/
def pre (t B : ℝ) : End W.room :=
  (D.panel W).low t * (m.plane W).chop 1 B

lemma pre_fix {f} (hf : f ∈ m.bound (W := W) t B) :
    m.pre t B ❯ f = f := by
  obtain ⟨ht,hB⟩ := FM.mem_inf.mp hf
  rw [pre,mul_act,(m.plane W).chop_fix zero_le_one hB,(D.panel W).mem_deg.mp ht]

lemma pre_bound (t B) (f : El W.room) :
    m.pre t B ❯ f ∈ m.bound t B := by
  rw [pre,mul_act]
  exact mem_inf.mpr ⟨(D.panel W).apply_low ..,
    (m.plane W).tayX_total zero_le_one 0 _ ((m.plane W).chop_spec zero_le_one ..).1⟩

lemma crop_pre_bound (t B) (f : El W.room) :
    (m.crop W * m.pre t B) ❯ f ∈ m.bound t (min B m.cap) := by
  let P := m.plane W
  obtain ⟨ht,hB⟩ := FM.mem_inf.mp (m.pre_bound t B f)
  rw [mul_act]
  refine mem_inf.mpr ⟨(P.mono.degX _).take (mem_top _) (P.mono.chop
    (P.homog_zero zero_le_one) (mem_top _) ((P.mono.degX _).gives ht) _),?_⟩
  rcases min_choice B m.cap with e|e <;> rw [e]
  · exact P.chop_total zero_le_one hB _
  · exact m.cropped W _

variable (W) (ne : seedOri.marker ≠ D.t.marker)

def trio (ne : seedOri.marker ≠ D.t.marker) : Triple W where
  X := aux seedOri
  P := m.plane W
  sx := show _ ≠ (aux D.t).key by simpa using ne
  sy := show _ ≠ (aux z).key by simpa using m.fresh
  coolX _ := aux_σ ..
  coolP := m.cool W
  wide := m.wide

variable {W}
include ne

lemma carries {u} (hu : u ∈ (W.deck seedOri).ring) :
    (m.plane W).Carries (End.coeHom u) :=
  ((m.plane W).mem_keep _).mp
    ((m.plane W).ring_le (m.trio W ne).sx (m.trio W ne).sy hu)

lemma pre_central (t B) : (W.deck seedOri).Central (m.pre t B) := by
  intro u hu
  exact ((W.pad_separate (m.trio W ne).sx hu).low t).symm.mul_left
    (links_comm.mp ((m.carries ne hu).chop zero_le_one _)).symm

lemma crop_central : (W.deck seedOri).Central (m.crop W) :=
  fun _ hu => (links_comm.mp ((m.carries ne hu).chop zero_le_one _)).symm

lemma tariff {M} (hm : M ≤ D.breadth) (ht : t ≤ D.stop D.t) :
    M + t + (m.trio W ne).rate * m.cap ≤ D.t.aperture := by
  let T := m.trio W ne
  change M + t + T.rate * (T.Z / 2) ≤ _
  rw [← mul_div_assoc,T.rate_eq]
  change M + t + D.t.aperture / 2 ≤ _
  unfold stop at ht
  linarith [D.wide']

variable {Q : ℕ}

lemma efficient_seed
    (hq : ∃ k : ℕ, Q = p ^ k) (ha : a ≤ d) (hr : D.s ≤ Q * (d - 5*a))
    (hm : Q * d ≤ D.breadth) (ht : t ≤ D.stop D.t) (c) :
    Sends (m.gradient W g * m.pre t B)
      (W.seed (aux seedOri) d a c) (m.bound (Q*d+t) (Q*d+B)) := by
  intro f hf
  obtain ⟨hf,y,hy,hv⟩ := (W.mem_seed ..).mp hf
  let P := m.plane W
  let e := m.crop W * m.pre t B
  have ce : (W.deck seedOri).Central e := fun _ hu =>
    (m.crop_central ne _ hu).mul_left (m.pre_central ne _ _ _ hu)
  have hz (x) : e ❯ x ∈ P.padY.deg m.cap :=
    mem_of_le (P.total_le_degY zero_le_one _) (by unfold e; rw [mul_act]; exact m.cropped W _)
  have he (i) : e ❯ y - ink i • (e ❯ f) ∈
      (W.deck seedOri).van (bud (digit i * c)).val (d - 4*a) := by
    simpa only [map_sub,map_zsmul] using ce.van (hv i)
  obtain ⟨ft,-⟩ := FM.mem_inf.mp (m.crop_pre_bound t B f)
  obtain ⟨yt,tot⟩ := FM.mem_inf.mp (m.crop_pre_bound t B y)
  obtain ⟨v,vt,vb,hv⟩ := (m.trio W ne).interpolate g c ha hq hr
    (m.tariff ne hm ht) (ce.deg hf) ft (hz _) (ce.deg hy) yt (hz _) tot he
  unfold e at hv
  simp only [mul_act] at hv
  rw [mul_act]
  exact mem_of_le (m.bound_mono le_rfl (add_le_add le_rfl (min_le_left ..)))
    (m.finish_bound g ((add_le_add hm (min_le_right ..)).trans m.wideZ) vt vb hv)

lemma efficient_slice
    (hq : ∃ k : ℕ, Q = p ^ k) (ha : a ≤ d) (hr : D.s ≤ Q * (d - 5*a))
    (hm : Q * d ≤ D.breadth) (ht : t ≤ D.stop D.t) (c) :
    Sends (m.gradient W g * m.pre t B)
      (W.slice (aux seedOri) d a c) (m.bound (Q*d+t) (Q*d+B)) := by
  refine closeBy_transfer _ _ ?_ ?_ (m.efficient_seed g ne hq ha hr hm ht c)
  · intro u hu
    exact (links_comm.mp (m.gradient_links g (m.carries ne hu))).symm.mul_left
      (m.pre_central ne t B _ hu)
  intro u hu x hx
  have k := m.carries ne hu
  obtain ⟨ht,hb⟩ := FM.mem_inf.mp hx
  exact mem_inf.mpr ⟨k.degX ht,k hb⟩

/-- Efficient interpolation on the span. In particular gives growth Q d
for each contributing slice at its own phase/amplitude. Here d denotes
the *upper* bin endpoint.

We ask t ≤ one quarter of T aperture; the parallel readings are literal
when total input degree ≤ half of Z aperture (otherwise we clip). -/
lemma efficient {M f} (hf : f ∈ W.span (aux seedOri) (Window.Gain p D.s M))
    (ht0 : 0 ≤ t) (ht : t ≤ D.stop D.t) (hb : f ∈ m.bound t B) :
    m.gradient W g ❯ f ∈ m.bound (M+t) (M+B) := by
  rcases le_total D.breadth M with hi|hi
  · exact mem_inf.mpr
      ⟨mem_of_le ((D.panel W).deg_mono (hi.trans (le_add_of_nonneg_right ht0)))
          (m.interpolate g f).1,
        mem_of_le ((m.plane W).total_mono _ (add_le_add hi le_rfl))
          (m.coarse g (FM.mem_inf.mp hb).2)⟩
  rw [← m.pre_fix hb,← mul_act]
  refine W.span_sends _ ?_ hf
  rintro d a ⟨ha,k,hr,hk⟩ c
  let q : ℕ := p ^ k
  have hq : (q:ℝ) * d ≤ M := by simpa [q]
  have hd : a ≤ d := by
    have hp : 0 < (p:ℝ)^k := pow_pos (by exact_mod_cast p.prop.pos) k
    linarith [nonneg_of_mul_nonneg_right (D.pos.le.trans hr) hp]
  exact (m.efficient_slice g ne (Q := q) ⟨k,rfl⟩ hd (by simpa [q]) (hq.trans hi) ht c).mono
    le_rfl (m.bound_mono (add_le_add hq le_rfl) (add_le_add hq le_rfl))

end Dial.Medium

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
