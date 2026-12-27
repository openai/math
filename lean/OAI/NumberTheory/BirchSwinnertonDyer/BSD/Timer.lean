module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gallery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Exp

/-!
# Reading clock exponentials on bands

If each bit of a clock preserves some tails, this extends to
the exponential. On each resulting band we have the exponential
of the clock with induced bits. This assertion uses integer depths
on the arithmetic side, not to be confused with the cells of the
dyadic clock face.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gallery

open CategoryTheory Depth P3.Vol

variable {i j : ℤ}

section

variable {D : Type*} [Category* D] [Preadditive D] {X : D}
  {G : Gallery X}

lemma Sends.pow {x : End X} (h : G.Sends G x.asHom i i) (n : ℕ) :
    G.Sends G (x^n).asHom i i := by
  induction n with
  | zero => rw [pow_zero]; exact id
  | succ n ih => rw [pow_succ]; exact h.comp ih

/-- The bits preserve the tail. -/
def Watches (G : Gallery X) (x : Bit X) (i : ℤ) : Prop :=
  ∀ n, G.Sends G (x.bit n).asHom i i

/-- The bits induce the given bits. -/
def ReadsBits (G : Gallery X) (x : Bit X) {i j : ℤ} (y : Bit (G.B i j)) : Prop :=
  ∀ n, G.Reads G (x.bit n).asHom (y.bit n).asHom

variable {x : Bit X} {y : Bit (G.B i j)}

lemma ReadsBits.lower (h : G.ReadsBits x y) : G.Watches x i :=
  fun n => (h n).lower

lemma ReadsBits.upper (h : G.ReadsBits x y) : G.Watches x j :=
  fun n => (h n).upper

lemma ReadsBits.digit (h : G.ReadsBits x y) (n : ℕ) (b : Bool) :
    G.Reads G (x.digit n b).asHom (y.digit n b).asHom := by
  cases b
  · exact Reads.id.sub (h n)
  · exact h n

lemma ReadsBits.cell (h : G.ReadsBits x y) {n : ℕ} (s : Fin n → Bool) :
    G.Reads G (x.cell s).asHom (y.cell s).asHom := by
  induction n with
  | zero => rw [Bit.cell_zero,Bit.cell_zero]; exact .id
  | succ n ih =>
    rw [Bit.cell_succ,Bit.cell_succ]
    exact (h.digit _ _).comp (ih _)

/-- Bits on the band. -/
def bandBits (lo : G.Watches x i) (hi : G.Watches x j) : Bit (G.B i j) where
  bit n := G.write _ _ ≫ (x.bit n).asHom ≫ G.read _ _
  idem n := by
    have h := (lo n).reads (hi n)
    rw [← sq]
    exact (h.pow 2).unique (by rw [sq,x.idem]; exact h)
  commute m n := by
    have hm := (lo m).reads (hi m)
    have hn := (lo n).reads (hi n)
    have e : (x.bit n).asHom ≫ (x.bit m).asHom = (x.bit m).asHom ≫ (x.bit n).asHom :=
      x.commute m n
    exact (hn.comp hm).unique (by rw [e]; exact hm.comp hn)

lemma reads_bandBits (lo : G.Watches x i) (hi : G.Watches x j) :
    G.ReadsBits x (bandBits lo hi) :=
  fun n => (lo n).reads (hi n)

variable [Linear ℝ D]

lemma Watches.pref (h : G.Watches x i) (n : ℕ) : G.Sends G (x.pref n).asHom i i := by
  induction n with
  | zero => rw [Bit.pref_zero]; exact .zero
  | succ n ih => rw [Bit.pref_succ]; exact ih.add ((h n).smul _)

lemma ReadsBits.pref (h : G.ReadsBits x y) (n : ℕ) :
    G.Reads G (x.pref n).asHom (y.pref n).asHom := by
  induction n with
  | zero => rw [Bit.pref_zero,Bit.pref_zero]; exact .zero
  | succ n ih => rw [Bit.pref_succ,Bit.pref_succ]; exact ih.add ((h n).smul _)

end

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {X : PropCat C} {G : Gallery X}

/-- Induced clock on a band. -/
structure ReadsClock (G : Gallery X) (x : Clock X)
    {i j : ℤ} (y : Clock (G.B i j)) : Prop where
  face : x.face = y.face
  bits : G.ReadsBits x.bits y.bits

variable {x : Clock X} {y : Clock (G.B i j)}

lemma ReadsClock.cell (h : G.ReadsClock x y) {n : ℕ} (s : Fin n → Bool) :
    G.Reads G (x.cell s) (y.cell s) :=
  h.bits.cell _

/-- Sandwiching tame bits yields a tame system on a depth-zero
band (if they are bits). -/
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Tame.of_flat {Y : PropCat C} {B : Bit X} {B' : Bit Y}
    (h : Clock.Tame B) (flat : ∀ a, Y.d a = 0)
    (w : Y ⟶ X) (r : X ⟶ Y)
    (e : ∀ n, w ≫ (B.bit n).asHom ≫ r = (B'.bit n).asHom) :
    Clock.Tame B' := by
  obtain ⟨_,hb⟩ := h
  obtain ⟨_,hw⟩ := w.pbound
  obtain ⟨_,hr⟩ := r.pbound
  have hp := ((hw.pconst _).comp (hb.bit.comp (hr.pconst _))).congr
    (fun p => congrArg MatSystem.Hom.mat (e p.2))
  refine ⟨.basic,hb.lt,(fun _ => rfl),(fun _ => rfl),hp.source,hp.target,
    .const ..,hp.entries_weak.of_le ?_⟩
  intro t
  simp [Entry.dx,Entry.dy,flat]

/-- Construct the clock on a depth-zero band. -/
def bandClock (lo : G.Watches x.bits i) (hi : G.Watches x.bits j)
    (flat : ∀ a, (G.B i j).d a = 0) :
    Clock (G.B i j) :=
  ⟨x.face, bandBits lo hi,
    x.tame.of_flat flat (G.write i j) (G.read i j) (fun _ => rfl)⟩

lemma reads_bandClock (lo : G.Watches x.bits i) (hi : G.Watches x.bits j)
    (flat : ∀ a, (G.B i j).d a = 0) :
    G.ReadsClock x (bandClock lo hi flat) :=
  ⟨rfl,reads_bandBits lo hi⟩

lemma ReadsClock.touch (h : G.ReadsClock x y) {l r : ℝ} (ht : x.Touch l r) :
    y.Touch l r := by
  intro n s hs
  rw [← h.face]
  exact ht s (fun e => hs (by rw [← (h.cell s).band,e, Limits.zero_comp, Limits.comp_zero]))

variable [Linear ℝ C] [CostLinear ℝ C]

open Filter Topology

lemma Watches.time (h : G.Watches x.bits i) : G.Sends G x.time.asHom i i := by
  have hp (n) : G.Sends G (x.pref n).asHom i i :=
    (Sends.id.smul _).add ((h.pref n).smul _)
  exact MatSystem.hom_ext (tendsto_nhds_unique (x.tendsto_pref _ _)
    ((x.tendsto_pref_left _).congr (fun n => by rw [(hp n).eq])))

lemma ReadsClock.pref (h : G.ReadsClock x y) (n : ℕ) :
    G.Reads G (x.pref n).asHom (y.pref n).asHom := by
  rw [Clock.pref_asHom,Clock.pref_asHom,h.face]
  exact (Reads.id.smul _).add ((h.bits.pref n).smul _)

lemma ReadsClock.time (h : G.ReadsClock x y) :
    G.Reads G x.time.asHom y.time.asHom where
  lower := h.bits.lower.time
  upper := h.bits.upper.time
  band := by
    have hp := x.tendsto_pref (G.write i j) (G.read i j)
    have hq := y.tendsto_pref_left (𝟙 _)
    simp only [(h.pref _).band] at hp
    simp only [Category.id_comp] at hq
    exact MatSystem.hom_ext (tendsto_nhds_unique hp hq)

open PMCat

abbrev pm (G : Gallery X) : Gallery ((static C).obj X) :=
  G.map (static C)

section
variable {Y : PropCat C} {H : Gallery Y}
    {f : (static C).obj X ⟶ (static C).obj Y}

lemma Sends.of_series (h : ∀ n, G.Sends H (series f n) i j) :
    G.pm.Sends H.pm f i j := by
  dsimp only [Sends,pm,Gallery.map]
  apply series_ext
  rw [series_comp,series_comp,series_comp,series_static,series_static]
  refine Formal.ext (fun n => ?_)
  rw [Formal.const_comp_apply,Formal.comp_const_apply,Formal.const_comp_apply]
  exact h n

lemma Reads.of_series {k l} {b : (static C).obj (G.B i j) ⟶ (static C).obj (H.B k l)}
    (h : ∀ n, G.Reads H (series f n) (series b n)) :
    G.pm.Reads H.pm f b where
  lower := .of_series (fun n => (h n).lower)
  upper := .of_series (fun n => (h n).upper)
  band := by
    dsimp only [pm,Gallery.map]
    apply series_ext
    rw [series_comp,series_comp,series_static,series_static]
    refine Formal.ext (fun n => ?_)
    rw [Formal.const_comp_apply,Formal.comp_const_apply]
    exact (h n).band

end

lemma Watches.exp (h : G.Watches x.bits i) : G.pm.Sends G.pm x.exp i i := by
  refine Sends.of_series (fun n => ?_)
  rw [Clock.series_exp,Formal.Exp_apply]
  exact (h.time.pow n).smul ((-1 : ℝ) ^ n / n.factorial)

lemma ReadsClock.exp (h : G.ReadsClock x y) : G.pm.Reads G.pm x.exp y.exp := by
  refine Reads.of_series (fun n => ?_)
  rw [Clock.series_exp, Clock.series_exp, Formal.Exp_apply, Formal.Exp_apply]
  exact (h.time.pow n).smul ((-1 : ℝ) ^ n / n.factorial)

lemma Watches.expInv (h : G.Watches x.bits i) : G.pm.Sends G.pm x.expInv i i := by
  refine Sends.of_series (fun n => ?_)
  rw [Clock.series_expInv,Formal.Exp_apply]
  have t : G.Sends G (-x.time).asHom i i := h.time.neg
  exact (t.pow n).smul ((-1 : ℝ) ^ n / n.factorial)

lemma ReadsClock.expInv (h : G.ReadsClock x y) : G.pm.Reads G.pm x.expInv y.expInv := by
  refine Reads.of_series (fun n => ?_)
  rw [Clock.series_expInv, Clock.series_expInv, Formal.Exp_apply, Formal.Exp_apply]
  have t : G.Reads G (-x.time).asHom (-y.time).asHom := h.time.neg
  exact (t.pow n).smul ((-1 : ℝ) ^ n / n.factorial)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gallery
