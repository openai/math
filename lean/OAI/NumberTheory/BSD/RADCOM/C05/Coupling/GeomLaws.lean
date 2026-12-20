module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.GeomData
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Eventual

/-! Eventual laws of geometric walls. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Geom
open Filter Sheet Sheet.Arr
open scoped Classical TensorProduct

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]
variable (G : Geom T C) (n : ℕ) {s t u : Finset ℕ} {A B H : HMat ℕ}
variable {x y z : T.A} {p q : Wall ℤ}

theorem src_gen (s A x) : (G.gen n s A x).src = G.R n s := (G.gen_on ..).src
theorem tgt_gen (s A x) : (G.gen n s A x).tgt = G.X n s A := (G.gen_on ..).tgt

attribute [local wt] src_gen tgt_gen
variable {f g : C.Arr}

namespace Acts
variable {G n}

theorem eq (h : G.Acts n s A B x f) (k : G.Acts n s A B x g) : f = g :=
  G.ext n h.on k.on fun _ hy ↦ by rw [h.comp_gen hy, k.comp_gen hy]

theorem eq' (h : G.Acts n s A B x f) (k : G.Acts n s A H y g)
    (e : B = H) (e' : x = y) : f = g := by
  subst H y; exact h.eq k

theorem id : G.Acts n s A A 1 (G.X n s A).id where
  on := ⟨rfl,rfl⟩
  mem h := by rwa [one_mul]
  comp_gen _ := by rwₒ [id_comp, one_mul]

theorem comp (k : G.Acts n s B H y g) (h : G.Acts n s A B x f) :
    G.Acts n s A H (y * x) (g ⊚ f) where
  on := k.on.comp h.on
  mem hz := by rw [mul_assoc]; exact k.mem (h.mem hz)
  comp_gen hz := by rw [comp_assoc, h.comp_gen hz, k.comp_gen (h.mem hz), mul_assoc]


theorem add (h : G.Acts n s A B x f) (k : G.Acts n s A B y g) :
    G.Acts n s A B (x+y) (f+g) where
  on := by have := h.on; have ko := k.on; wt
  mem hz := by rw [add_mul]; exact Submodule.add_mem _ (h.mem hz) (k.mem hz)
  comp_gen hz := by
    have := h.on; have ko := k.on
    rwₒ [add_comp, h.comp_gen hz, k.comp_gen hz, add_mul, G.gen_add n (h.mem hz) (k.mem hz)]

theorem scalar (a : KB) : G.Acts n s A A (algebraMap KB T.A a) ((G.X n s A).sca a) where
  on := by wt
  mem hz := by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ a hz
  comp_gen hz := by rwₒ [sca_comp, ← Algebra.smul_def, G.gen_smul n a hz]

end Acts

theorem laws [T.Laws] (hs : ↑s ⊆ G.pool) :
    WallRep.ELaws G.F (fun n ↦ (G.W n).wall s) (D s) where
  on a hp := (G.Dacts hs a hp).mono fun _ d ↦ d.on
  zero a hp z := by
    filter_upwards [G.Dacts hs a hp, (G.inp.zero (G.col hs) hp z).filter_mono G.le]
      with n d e
    exact d.eq' .id (by rw [Wall.wt_zero z, add_zero]) e
  add a hp hq same := by
    filter_upwards [G.Dacts hs a hp, G.Dacts hs (a.step hp) hq,
      G.Dacts hs a ((WallDom.rat_closed s).step_add hp hq),
      (G.inp.add (G.col hs) hp hq same).filter_mono G.le] with n d d' c e
    exact c.eq' (d'.comp d) (by rw [same.wt_add, add_assoc]) (e.trans (mul_comm ..))
  comm a hp hq := by
    filter_upwards [G.Dacts hs a hp, G.Dacts hs (a.step hp) hq,
      G.Dacts hs a hq, G.Dacts hs (a.step hq) hp] with n d d' e e'
    exact (d'.comp d).eq' (e'.comp e) (add_right_comm ..) (mul_comm ..)

theorem markLaws [T.Laws] (hs : ↑s ⊆ G.pool) :
    WallRep.EMarkLaws G.F (fun n ↦ (G.W n).wall s) (D s) (D s).Valid
      (fun n ↦ G.mark n s) where
  on a b x := (G.Macts hs a b x).mono fun _ m ↦ m.on
  one a := (G.Macts hs a (WallDom.valid_zero ..) T.one_mem).mono fun _ m ↦
    m.eq' .id (add_zero _) rfl
  add a b x y := by
    filter_upwards [G.Macts hs a b x, G.Macts hs a b y,
      G.Macts hs a b (Submodule.add_mem _ x y)] with n v w m
    exact m.eq (v.add w)
  comm a b x hp := by
    filter_upwards [G.Dacts hs a hp, G.Macts hs (a.step hp) b x,
      G.Macts hs a b x, G.Dacts hs (a.add b) hp] with n d d' e e'
    exact (d'.comp d).eq' (e'.comp e) (add_right_comm ..) (mul_comm ..)
  mul {A H K x₀ y₀} a b c x y := by
    filter_upwards [G.Macts hs a b x, G.Macts hs (a.add b) c y,
      G.Macts hs a (b.add c) (x:=y₀*x₀) (by rw [mul_comm]; exact T.mul_mem x y)] with n v w m
    exact m.eq' (w.comp v) (add_assoc ..).symm rfl

theorem linear [T.Laws] (hs : ↑s ⊆ G.pool) :
    WallRep.EMarkLinear G.F (fun n ↦ (G.W n).wall s) (D s)
      (fun n ↦ G.mark n s) :=
  fun _ a z ↦ (G.Macts hs a (WallDom.valid_zero ..) (T.scalar_mem z)).mono fun _ m ↦
    m.eq' (.scalar z) (add_zero _) rfl

namespace Splits

variable {G n} {d e : C.Arr}

theorem left (l : G.Splits n s t A B f) (r : G.Splits n s t (A+H) B g)
    (h : G.Acts n s A (A+H) z d) (k : G.Acts n (s ∪ t) (A+B) (A+B+H) z e) :
    g ⊚ d * (G.X n t B).id = e ⊚ f := by
  have := h.on
  refine G.ext₂ n ?_ (k.on.comp l.on) fun x hx y hy ↦ ?_
  · rw [add_right_comm]; exact r.on.comp (by wt)
  rwₒ [comp_assoc, ← comp_mul_comp, h.comp_gen hx, id_comp, r.comp_gen (h.mem hx) hy,
    comp_assoc, l.comp_gen hx hy, ← comp_assoc, k.comp_gen (l.mem hx hy),
    add_right_comm, mul_assoc]


theorem right (l : G.Splits n s t A B f) (r : G.Splits n s t A (B+H) g)
    (h : G.Acts n t B (B+H) z d) (k : G.Acts n (s ∪ t) (A+B) (A+B+H) z e) :
    g ⊚ (G.X n s A).id * d = e ⊚ f := by
  have := h.on
  refine G.ext₂ n ?_ (k.on.comp l.on) fun x hx y hy ↦ ?_
  · rw [add_assoc]; exact r.on.comp (by wt)
  rwₒ [comp_assoc, ← comp_mul_comp, h.comp_gen hy, id_comp, r.comp_gen hx (h.mem hy),
    comp_assoc, l.comp_gen hx hy, ← comp_assoc, k.comp_gen (l.mem hx hy),
    add_assoc, mul_left_comm x z y]

theorem comm (l : G.Splits n s t A B f) (r : G.Splits n t s B A g)
    (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (st : Disjoint s t) :
    g ⊚ (G.X n s A).swap (G.X n t B) = f := by
  refine G.ext₂ n ?_ l.on fun x hx y hy ↦ ?_
  · rw [Finset.union_comm, add_comm]; exact r.on.comp (by wt)
  rwₒ [comp_assoc, Ob.swap_nat_on (G.gen_on ..) (G.gen_on ..), ← comp_assoc, r.comp_gen hy hx, comp_assoc,
    G.mu_comm n hs ht st, l.comp_gen hx hy, Finset.union_comm, add_comm, mul_comm y x]


omit [C.Tensor] [C.Length] [C.Linear KB] in
private theorem chain {a : C.Arr} {X Y : C.Ob}
    (p : a.tgt = X) (q : a.src = Y) : X.id ⊚ a = a ⊚ Y.id := by
  rw [id_comp p, comp_id q]

theorem assoc (l : G.Splits n s t A B f) (r : G.Splits n t u B H g)
    (l' : G.Splits n (s ∪ t) u (A+B) H d) (r' : G.Splits n s (t ∪ u) A (B+H) e)
    (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (hu : ↑u ⊆ G.pool)
    (st : Disjoint s t) (su : Disjoint s u) (tu : Disjoint t u) :
    d ⊚ f * (G.X n u H).id = e ⊚ (G.X n s A).id * g := by
  have lf := l.on; have rg := r.on
  refine G.ext₃ n (s:=s) (t:=t) (u:=u) (A:=A) (B:=B) (H:=H)
    (l'.on.comp (by wt)) ?_ fun x hx y hy z hz ↦ ?_
  · rw [mul_assoc, Finset.union_assoc, add_assoc]; exact r'.on.comp (by wt)
  have lm := l.mu_on; have rm := r.mu_on
  rwₒ [comp_assoc, ← comp_mul_comp, l.comp_gen hx hy,
    chain (G.gen_on ..).tgt (G.gen_on ..).src, comp_mul_comp, ← comp_assoc,
    l'.comp_gen (l.mem hx hy) hz, comp_assoc, G.mu_assoc n hs ht hu st su tu]

  symm
  rwₒ [comp_assoc, mul_assoc, ← comp_mul_comp, r.comp_gen hy hz,
    chain (G.gen_on ..).tgt (G.gen_on ..).src, comp_mul_comp, ← comp_assoc,
    r'.comp_gen hx (r.mem hy hz), comp_assoc, Finset.union_assoc, add_assoc, mul_assoc]

end Splits

variable [T.Laws] [C.Compatible KB]

theorem mul_unit (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) :
    ∀ᶠ n in G.F, G.mul n s ∅ A 0 = (G.X n s A).id := by
  filter_upwards [G.unit, G.splits hs G.empty (by simp) a (WallDom.valid_zero ..)]
    with n ⟨m, unit, g⟩ s
  refine G.ext n ?_ ⟨rfl,rfl⟩ fun x hx ↦ ?_
  · simpa [unit] using s.on
  have e := s.comp_gen hx m
  rwₒ [g, Ob.id_one, mul_one, Finset.union_empty, add_zero, mul_one,
    G.mu_unit n hs, comp_id] at e
  rwₒ [id_comp]; exact e


abbrev walls (n) := (G.W n).toTensorWalls

theorem action : TensorWalls.ERightAction G.F G.walls G.pool D D G.walls where
  on hs ht st a b := (G.splits hs ht st a b).mono fun _ s ↦ s.on
  iso hs ht st a b := (G.splits hs ht st a b).mono fun _ s ↦ s.iso
  mul_unit hs a := G.mul_unit hs a
  assoc hs ht hu st su tu a b c := by
    filter_upwards [G.splits hs ht st a b, G.splits ht hu tu b c,
      G.splits (G.un hs ht) hu (by simp [su,tu]) (plus a b) c,
      G.splits hs (G.un ht hu) (by simp [st,su]) a (plus b c)]
      with n l r l' r'
    exact l.assoc r l' r' hs ht hu st su tu
  d_left hs ht st a b hp := by
    filter_upwards [G.splits hs ht st a b, G.splits hs ht st (a.step hp) b,
      G.Dacts hs a hp,
      G.Dacts (G.un hs ht) (plus a b) (hp.mono Finset.subset_union_left)]
      with n l r h k using l.left r h k
  d_right hs ht st a b hp := by
    filter_upwards [G.splits hs ht st a b, G.splits hs ht st a (b.step hp),
      G.Dacts ht b hp,
      G.Dacts (G.un hs ht) (plus a b) (hp.mono Finset.subset_union_right)]
      with n l r h k using l.right r h k


abbrev grades (s) := (D s).Valid

theorem compat : Padded.EMarkCompat G.F G.W G.pool D D grades G.walls := by
  intro s t A B H x hs ht st a b c hx
  change (D s).Valid H at c
  filter_upwards [G.splits hs ht st a b, G.splits hs ht st (a.add c) b,
    G.Macts hs a c hx, G.Macts (G.un hs ht) (plus a b) (c.mono Finset.subset_union_left) hx]
    with n l r h k using l.left r h k

theorem elaws : Padded.ELaws G.F G.W G.pool D D grades G.walls where
  action := G.action
  compat := G.compat
  laws hs := G.laws hs
  linear hs := G.linear hs
  markLaws hs := G.markLaws hs

theorem sym : TensorWalls.ESym G.F G.walls G.pool D where
  unit := G.unit.mono fun _ h ↦ h.2.1
  comm hs ht st a b := by
    filter_upwards [G.splits hs ht st a b, G.splits ht hs st.symm b a] with n l r
    exact l.comm r hs ht st

end OAI.NumberTheory.BSD.RADCOM.C05.Geom
