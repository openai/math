module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Compression


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

/-- Looking for fresh wide markers. -/
def wideMarkers : Filter Ori := comap Ori.aperture atTop

lemma eventually_wide (M) : ∀ᶠ z in wideMarkers, M ≤ z.aperture :=
  tendsto_comap (eventually_ge_atTop M)

lemma eventually_other (u : Ori) : ∀ᶠ z in wideMarkers, u.marker ≠ z.marker := by
  filter_upwards [show ∀ᶠ z in wideMarkers, u.aperture < z.aperture
    from tendsto_comap (eventually_gt_atTop u.aperture)] with z hz using
    fun e => hz.ne (congrArg (fun x : Marker => (x.width : ℝ)) e)


instance : wideMarkers.NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨M,hM⟩ := mem_atTop_sets.mp ht
  obtain ⟨q,hq⟩ := exists_rat_gt (max M 0)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  exact ⟨Marker.ori ⟨q, by exact_mod_cast h₂, 0⟩, hM _ h₁.le⟩

namespace Stroke

def scale (u : (TiltInt p)ˣ) : Stroke p := ⟨u,0⟩
def self : Stroke p := scale 1
def shift (b : TiltInt p) : Stroke p := ⟨1,-b⟩

@[simp] lemma scale_read (u) (c : TiltInt p) : (scale u).read c = (u: TiltInt p) * c := add_zero _
@[simp] lemma self_read (c : TiltInt p) : self.read c = c := by simp [self]
@[simp] lemma shift_read (b) (c : TiltInt p) : (shift b).read c = c-b := by
  simp [shift,read,sub_eq_add_neg]

end Stroke

namespace Console
variable {K : Type*} [Zero K] [One K] [Inv K] {u : Pitch}
    {C : Type*} [Category* C] [Abelian C] {X : C}
    {k : Console K (End X) u} {a b : End X}

lemma Central.mul (h : k.Central a) (h' : k.Central b) : k.Central (a*b) :=
  fun _ hs => (h _ hs).mul_left (h' _ hs)

lemma Central.pow (h : k.Central a) (n : ℕ) : k.Central (a^n) :=
  fun _ hs => (h _ hs).pow_left n


lemma test_echo {S} (hs : k.Stable S) {d} (hd : 0 < d)
    (ha : k.Central a) (hb : k.Central b) (c)
    (h : ∀ ⦃x⦄, x ∈ S → x ∈ k.deg d →
      a ❯ x - b ❯ x ∈ k.van c d)
    {x} (hx : x ∈ S) : a ❯ x = b ❯ x :=
  test_value hs hd ha hb (fun _ hx hd => sub_eq_zero.mp
    (k.detect (Subobject.sub_mem _ (ha.deg hd) (hb.deg hd)) (h hx hd))) hx

end Console

namespace Dial

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (D : Dial p) (W : Window p C)

lemma medium : ∀ᶠ z in wideMarkers, D.Medium z := by
  filter_upwards [eventually_other D.t,eventually_other seedOri,eventually_wide D.t.aperture]
    with _ h h' hw using ⟨h,h',hw⟩

lemma eventually_stop (M) : ∀ᶠ z in wideMarkers, M ≤ D.stop z :=
  (eventually_wide (M*4)).mono (fun _ h => (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr h)

/-- At mod p on an efficient piece stable under all auxiliary consoles
and write. -/
structure Tuned (V : Subobject W.room) : Prop where
  char : (p : End W.room) = 0
  fast : D.Fast W V
  stable (z) : (W.deck z).Stable V
  write {z} (m : D.Medium z) (g) : Pres (m.write W g) V

namespace Tuned
variable {D W} {V : Subobject W.room} (h : D.Tuned W V)
    {z : Ori} (m : D.Medium z) {f : El W.room}
include h

lemma spec (g : Stroke p) (c) (hf : f ∈ V)
    (hd : f ∈ (W.deck z).deg (D.stop z)) :
    m.write W g ❯ f - D.note W (g.read c) ❯ f ∈ (W.deck z).van (bud c).val D.echo :=
  m.specialize h.fast _ _ hf hd


lemma write_scale (u : (TiltInt p)ˣ) (hf : f ∈ V)
    (hd : f ∈ (W.deck z).deg (D.stop z)) :
    m.write W (.scale u) ❯ f = D.note W u ❯ m.write W .self ❯ f := by
  have ha : Signature W z V (D.stop z) (bud 0) (bud 1) (D.note W u)
      D.cost D.gain D.echo (m.write W (.scale u)) := by
    refine ⟨fun hv _ hd => m.cost h.fast _ hv hd,
      fun _ hd hr => m.gain_zero (by simp) hd hr, fun hv hd => ?_⟩
    simpa using h.spec m (.scale u) 1 hv hd
  have c := m.note W u
  have hb : Signature W z V (D.stop z) (bud 0) (bud 1) (D.note W u)
      D.cost D.gain D.gain (D.note W u * m.write W .self) := by
    refine ⟨fun hv _ hd => ?_,fun _ hd hr => ?_,fun _ hd => ?_⟩
    · rw [mul_act]; exact c.deg (m.cost h.fast _ hv hd)
    · rw [mul_act]; exact c.van (m.gain_zero (by simp) hd hr)
    · rw [mul_act,← map_sub]; exact c.van (m.mark_one (by simp) hd)
  rw [← mul_act]
  refine ha.unique hb (h.stable _) (by simpa using apart_zero_one) ?_ hf hd hd
  rw [max_self,min_self]
  unfold echo
  cases min_choice (D.s/5) D.gain <;> linarith [D.cost_ub,D.gain_lb,D.pos]


lemma mul_unit (u : (TiltInt p)ˣ) (b) (hf : f ∈ V) :
    D.note W (u*b) ❯ f = D.note W u ❯ D.note W b ❯ f := by
  obtain ⟨z,m⟩ := D.medium.exists
  rw [← mul_act]
  refine Console.test_echo (h.stable z) D.echo_pos (m.note W _)
    ((m.note W _).mul (m.note W _)) (bud b).val ?_ hf
  intro x hx hd
  have hx' := m.below hd D.echo_le
  have ha := h.spec m (.scale u) b hx hx'
  rw [h.write_scale m u hx hx',Stroke.scale_read] at ha
  have hb := (m.note W u).van (h.spec m .self b hx hx')
  rw [Stroke.self_read,map_sub] at hb
  rw [mul_act]
  simpa using Subobject.sub_mem _ hb ha

lemma add_unit (b) (u : (TiltInt p)ˣ) (hf : f ∈ V) :
    D.note W (b+u) ❯ f = D.note W b ❯ f + D.note W u ❯ f := by
  obtain ⟨a,rfl⟩ : ∃ a, b = u*a := ⟨(u⁻¹).val * b, by simp⟩
  rw [show (u:TiltInt p)*a + u = u*(a+1) by ring, h.mul_unit _ _ hf,D.note_add_one W h.char,
    add_act,one_act,map_add,h.mul_unit _ _ hf]


omit h in
private lemma as_unit (b : TiltInt p) :
    ∃ u : (TiltInt p)ˣ, b = u ∨ b = u + 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self b with ⟨⟨u,hu⟩⟩|⟨⟨u,hu⟩⟩
  · exact ⟨u,.inl hu.symm⟩
  · exact ⟨-u,.inr (by rw [Units.val_neg,hu]; ring)⟩

lemma add (a b) (hf : f ∈ V) :
    D.note W (a+b) ❯ f = D.note W a ❯ f + D.note W b ❯ f := by
  obtain ⟨u,rfl|rfl⟩ := as_unit b
  · exact h.add_unit _ _ hf
  · rw [← add_assoc,D.note_add_one W h.char,D.note_add_one W h.char,
      add_act,add_act,h.add_unit _ _ hf,add_assoc]

lemma sub (a b) (hf : f ∈ V) :
    D.note W (a-b) ❯ f = D.note W a ❯ f - D.note W b ❯ f := by
  rw [eq_sub_iff_add_eq, ← h.add _ _ hf,sub_add_cancel]

lemma mul (a b) (hf : f ∈ V) :
    D.note W (a*b) ❯ f = D.note W a ❯ D.note W b ❯ f := by
  obtain ⟨u,rfl|rfl⟩ := as_unit a
  · exact h.mul_unit _ _ hf
  · rw [add_mul,one_mul,h.add _ _ hf,h.mul_unit _ _ hf,D.note_add_one W h.char,
      add_act,one_act]


lemma pow (a) (n : ℕ) (hf : f ∈ V) :
    D.note W (a^n) ❯ f = (D.note W a)^n ❯ f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',h.mul _ _ hf,ih,mul_act]

lemma write_shift (b) (hf : f ∈ V) (hd : f ∈ (W.deck z).deg (D.stop z)) :
    m.write W .self ❯ f - D.note W b ❯ f = m.write W (.shift b) ❯ f := by
  refine sub_eq_zero.mp (W.van_all (aux z) D.echo_pos fun c => ?_)
  have ha := h.spec m .self c hf hd
  have hb := h.spec m (.shift b) c hf hd
  rw [Stroke.self_read] at ha
  rw [Stroke.shift_read,h.sub _ _ hf] at hb
  convert Subobject.sub_mem _ ha hb using 1
  abel

lemma write_van (b) (hf : f ∈ V) (hd : f ∈ (W.deck z).deg (D.stop z)) :
    m.write W .self ❯ f - D.note W b ❯ f ∈ (W.deck z).van (bud b).val D.gain := by
  rw [h.write_shift m b hf hd]
  exact m.mark_zero (by simp) hd


/-! Compare notes across dials: if the reading depths are related
(to a small tolerance) by a Frobenius, the same goes for the notes. -/

private lemma orbit_ink (i : Fp p) (hf : f ∈ V) {d r} (hd : f ∈ (W.deck z).deg d)
    (hv : f ∈ (W.deck z).van (bud (digit i)).val r)
    (n : ℕ) (hn : d + n*D.cost ≤ D.stop z) :
    let x := (m.write W .self - (ink i : End W.room))^n ❯ f
    x ∈ V ∧ x ∈ (W.deck z).deg (d+n*D.cost) ∧
      x ∈ (W.deck z).van (bud (digit i)).val (r+n*D.gain) := by
  simp only
  induction n with
  | zero => simpa using And.intro hf (And.intro hd hv)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul,one_mul,← add_assoc] at hn
    have hn' := (le_add_of_nonneg_right D.cost_pos.le).trans hn
    obtain ⟨hx,hxd,hxv⟩ := ih hn'
    rw [pow_succ',mul_act,sub_act,intCast_act,Nat.cast_succ]
    simp only [add_mul,one_mul,← add_assoc]
    refine ⟨V.sub_mem (h.write m _ hx) (Plane.zsmul_mem _ hx),
      Subobject.sub_mem _ (m.cost h.fast _ hx hxd)
        (Plane.zsmul_mem _ (mem_of_le
          ((W.deck z).deg_mono (le_add_of_nonneg_right D.cost_pos.le)) hxd)), ?_⟩
    exact m.gain_at (Stroke.self_read (digit i))
      (mem_of_le ((W.deck z).deg_mono hn') hxd) hxv


lemma orbit (hf : f ∈ V) {d} (hd : f ∈ (W.deck z).deg d)
    (n : ℕ) (hn : d + n*D.cost ≤ D.stop z) :
    let x := (m.write W .self)^n ❯ f
    x ∈ V ∧ x ∈ (W.deck z).deg (d+n*D.cost) ∧
      x ∈ (W.deck z).van (bud 0).val (n*D.gain) := by
  simpa using! h.orbit_ink m 0 hf hd (r := 0) (by simp [Console.van_top _ _ le_rfl]) n hn

lemma signature_pow {n : ℕ} {d} (pn : ∃ k : ℕ, n = (p : ℕ)^k)
    (hn : d + n*D.cost ≤ D.stop z) :
    Signature W z V d (bud 0) (bud 1) 1
      (n*D.cost) (n*D.gain) (n*D.gain) ((m.write W .self)^n) where
  bound hv he hd :=
    (h.orbit m hv hd n ((add_le_add_left he _).trans hn)).2.1
  at_c hv hd hr := by
    simpa using (h.orbit_ink m 0 hv hd (by rwa [map_zero]) n hn).2.2
  at_c' hv hd := by
    have he : (m.write W .self)^n - 1 = (m.write W .self - 1)^n := by
      nontriviality (End W.room)
      let : CharP (End W.room) p := (CharP.charP_iff_prime_eq_zero p.prop).mpr h.char
      obtain ⟨_,rfl⟩ := pn
      rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _),one_pow]
    rw [← sub_act,he]
    simpa using (h.orbit_ink m 1 hv hd (r := 0) (by simp [Console.van_top _ _ le_rfl]) n hn).2.2


lemma write_pow_van (b) (hf : f ∈ V) {d} (hd : f ∈ (W.deck z).deg d)
    (n : ℕ) (hn : d + n*D.cost ≤ D.stop z) :
    (m.write W .self)^n ❯ f - D.note W (b^n) ❯ f ∈ (W.deck z).van (bud b).val D.gain := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hn
    have hn' := (le_add_of_nonneg_right D.cost_pos.le).trans hn
    obtain ⟨hx,hxd,_⟩ := h.orbit m hf hd n hn'
    rw [pow_succ',mul_act,pow_succ',h.mul _ _ hf]
    rw [← sub_add_sub_cancel _ (D.note W b ❯ (m.write W .self)^n ❯ f)]
    exact Subobject.add_mem _
      (h.write_van m b hx (mem_of_le ((W.deck z).deg_mono hn') hxd))
      (by rw [← map_sub]; exact (m.note W b).van (ih hn'))

lemma compare_pow {E : Dial p} (h' : E.Tuned W V)
    (n : ℕ) (pn : ∃ k : ℕ, n = (p : ℕ)^k)
    (h1 : n * D.s ≤ 1.1 * E.s) (h2 : E.s ≤ 1.1 * (n * D.s))
    (b) (hf : f ∈ V) :
    D.note W (b^n) ❯ f = E.note W b ❯ f := by
  let d := min D.echo E.echo
  obtain ⟨z,m,m',hn⟩ := (D.medium.and (E.medium.and
    (D.eventually_stop (d + n*D.cost)))).exists
  have hd0 : 0 < d := lt_min D.echo_pos E.echo_pos
  have hd1 : d ≤ D.gain := min_le_of_left_le (by unfold echo; linarith [D.gain_lb,D.pos])

  have hd2 : d ≤ E.gain := min_le_of_right_le (by unfold echo; linarith [E.gain_lb,E.pos])
  refine Console.test_echo (h.stable z) hd0 (m.note W _) (m'.note W _) (bud b).val ?_ hf
  intro x hx hd
  have hd' := m'.below hd (min_le_of_right_le E.echo_le)
  have eq := (h.signature_pow m pn hn).unique
    (m'.signature h'.fast (Stroke.self_read 0) (Stroke.self_read 1)) (h.stable z)
    (by simpa using apart_zero_one) (by
      have hu : 0.8 * E.s ≤ min (n * D.gain) E.gain := by
        have := mul_le_mul_of_nonneg_left D.gain_lb (Nat.cast_nonneg (α := ℝ) n)
        exact le_min (by linarith [E.pos]) (by linarith [E.pos,E.gain_lb])
      have := mul_le_mul_of_nonneg_left D.cost_ub (Nat.cast_nonneg (α := ℝ) n)
      exact max_lt (by linarith [E.pos]) (by linarith [E.pos,E.cost_ub]))
    hx hd hd'
  have ha := h.write_pow_van m b hx hd n hn
  have hb := h'.write_van m' b hx hd'
  rw [eq] at ha
  simpa using Subobject.sub_mem _
    (mem_of_le ((W.deck z).van_anti _ hd2) hb)
    (mem_of_le ((W.deck z).van_anti _ hd1) ha)

end Tuned
end Dial
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
