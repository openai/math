module
public import OAI.NumberTheory.HeckeWeil.EN.PromoteBasic
public import OAI.NumberTheory.HeckeWeil.EN.Tiny

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

/-- Approximable by states with some lower bound. -/
def Bottomed (x : G A) : Prop := x ∈ closure {x | ∃ t, Lower x t}

/-- Approximable by states with some upper bound. -/
def Topped (x : G A) : Prop := x ∈ closure {x | ∃ t, Upper x t}

variable {x : G A} {y : G B}

lemma bottomed {t} (hx : Lower x t) : Bottomed x := subset_closure ⟨_, hx⟩
lemma topped {t} (hx : Upper x t) : Topped x := subset_closure ⟨_, hx⟩

lemma member_bottomed (hx : Member x) : Bottomed x :=
  closure_mono (by rintro _ ⟨_, a, _, l, _⟩; exact ⟨a, l⟩) hx

lemma member_topped (hx : Member x) : Topped x :=
  closure_mono (by rintro _ ⟨_, _, b, _, u⟩; exact ⟨b, u⟩) hx

lemma emBot (x : Em G A) : Bottomed x.val := member_bottomed x.mem
lemma emTop (x : Em G A) : Topped x.val := member_topped x.mem

lemma Bottomed.tensor (hx : Bottomed x) (hy : Bottomed y) : Bottomed (x ⊗ₑ y) := by
  have h : (x, y) ∈ closure ({x | ∃ t, Lower x t} ×ˢ {y | ∃ t, Lower y t}) :=
    by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  refine map_mem_closure (f := fun p => p.1 ⊗ₑ p.2) continuous_tensor h ?_
  rintro ⟨x, y⟩ ⟨⟨_, a⟩, ⟨_, b⟩⟩
  exact ⟨_, (a.mono (min_le_left ..)).tensor (b.mono (min_le_right ..))⟩

/-- Zero-rate registers have only one anchor. -/
lemma anchor_unique (h : A.rate = 0) (a b : ℝ) : (anchor a : G A) = anchor b := by
  rw [← dist_eq_zero, dist_anchor, G.rate_eq, h]
  simp

variable [EA G]

lemma tiny_emit {f : Value A B} (hf : Tiny f) (hx : Bottomed x) (hy : Topped y) :
    Emit x f y := by
  have h : (x, y) ∈ closure ({x | ∃ t, Lower x t} ×ˢ {y | ∃ t, Upper y t}) :=
    by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  refine show (x, y) ∈ {p | Emit p.1 f p.2} from
    closure_minimal ?_ (isClosed_emit f) h
  rintro ⟨x, y⟩ ⟨⟨a, l⟩, ⟨b, u⟩⟩
  obtain ⟨_, hr, g, k, rfl⟩ := hf.factor
  have e := l.emit_anchor g
  rw [anchor_unique hr a b] at e
  exact (e.map_val k).trans u

lemma emit_congr (hx : Bottomed x) (hy : Topped y) {f g : Value A B}
    (h : Tiny (f - g)) : Emit x f y ↔ Emit x g y :=
  ⟨fun e => by simpa using e.sub (tiny_emit h hx hy),
    fun e => by simpa using (tiny_emit h hx hy).add e⟩

lemma qcomp {g : Value B C} (hg : Quasi g) {z : G C}
    (hx : Bottomed x) (hy : Bottomed y) (hz : Topped z)
    {f : Value A B} (h : Emit x f y) (k : Emit y g z) : Emit x (g ∘ₑ f) z := by
  -- The joint state reads g(b) and g(b+f(a)).
  let u := Value.snd A B
  let v := f ∘ₑ Value.fst A B
  have e : Emit (x ⊗ₑ y) (g ∘ₑ (u + v)) z :=
    (emit_act_iff (Gate.shear f) _ (g ∘ₑ u) _).mp (h.symm ▸ k.snd x)
  have e' := (emit_congr (hx.tensor hy) hz (hg.add_mod u v)).mp e
  have e'' := e'.sub (show Emit (x ⊗ₑ y) (g ∘ₑ u) z from k.snd x)
  rw [add_sub_cancel_left] at e''
  rw [← disp_eq_zero, ← disp_fst _ _ _ y]
  exact e''.disp

lemma eqcomp {g : Value B C} (hg : Quasi g) {x : Em G A} {y : Em G B} {z : Em G C}
    {f : Value A B} (h : Emit x.val f y.val) (k : Emit y.val g z.val) :
    Emit x.val (g ∘ₑ f) z.val :=
  qcomp hg (emBot _) (emBot _) (emTop _) h k

lemma emit_tiny {f : Value A B} (hf : Tiny f) {a} (hx : Lower x a) (v : Em G B) :
    Emit x f v.val :=
  tiny_emit hf (bottomed hx) (emTop _)

lemma emit_comp {f : Value A B} (hf : Quasi f) {x : G C} {a} (hx : Lower x a)
    {g : Value C A} {u : Em G A} {v : Em G B} (h : Emit x g u.val) (k : Emit u.val f v.val) :
    Emit x (f ∘ₑ g) v.val :=
  qcomp hf (bottomed hx) (emBot _) (emTop _) h k

variable [EmAPI] [ProjLaw G]

lemma qport (x : Em G (A ×ₑ B)) {g : Value A C} (hg : Quasi g) (z : Em G C) :
    Emit x.port.val g z.val ↔ Emit x.val (g ∘ₑ Value.fst _ _) z.val := by
  constructor
  · exact eqcomp hg (port_emit x)
  · rw [val_port]; exact grade1 _

lemma qrow {f : Value A C} {g : Value B C} (hf : Quasi f) (hg : Quasi g)
    (x : Em G A) (y : Em G B) (z : Em G C) :
    Emit (x ⊞ₑ y).val (f.row g) z.val ↔
      Emit x.val f z.val ∧ Emit y.val g z.val := by
  constructor
  · intro h
    constructor
    · have l : Emit x.val (Value.inl _ _) (x ⊞ₑ y).val := by
        rw [val_box]; exact (member_self x.mem).inl _
      apply (emit_congr (emBot _) (emTop _) _).mp (eqcomp (hf.row hg) l h)
      convert Tiny.const (A := A) (B := C) (fun i => g i 0) using 1
      ext; simp
    · have r : Emit y.val (Value.inr _ _) (x ⊞ₑ y).val := by
        rw [val_box]; exact (member_self y.mem).inr _
      apply (emit_congr (emBot _) (emTop _) _).mp (eqcomp (hf.row hg) r h)
      convert Tiny.const (A := B) (B := C) (fun i => f i 0) using 1
      ext; simp
  · rw [val_box]
    exact fun h => h.1.row h.2

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
