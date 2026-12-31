module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Verdure
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Friends
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap

/-!
# Mail carrier across a grant: changing depth and axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald


section

open Studio Local Fabric DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {k j : Set D} {d e : D} {x y : ℝ →+o D} {w : ℝ}

lemma cancel_cap (reg : F.RadReg y k) (a : F.CoTimer x y k) (b : F.CoTimer y x k)
    (nw : 0 ≤ w) (h : e = d + y w) (i : d ≤ e) :
    Function.Injective (F.capUp [x] k i).f := by
  obtain rfl : d = e - y w := by rw [h,add_sub_cancel_right]
  intro u v ez
  have eq : (b.capTo _).map.f u = (b.capTo _).map.f v := by
    apply (F.capShort y reg e nw).inj
    unfold capUp at *
    rw [(b.capTo _).diamond _ (F.capUpTo _ _ i) (b.capTo _) u,
      (b.capTo _).diamond _ (F.capUpTo _ _ i) (b.capTo _) v,ez]
  have f := congrArg (a.capTo _).map.f eq
  simpa only [CapTo.map_trans, CapTo.map_self] using f

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- Cap transport of clock data (source y-axis). -/
structure Postage (f : F.cap [y] j e ⟶d F.cap [x] k d) : Prop where
  start (ne : 0 ≤ e) (c : F.CapTo [y] j 0 [x] k d) (z) :
    f.f ((F.capUp [y] j ne).f z) = c.map.f z
  comm (l : Lit p F y) (t : F.CapSeen y [x] k d) (r) :
    (l.capAct t r).comp f = f.comp (l.capOne _ _ r)

variable (p) in
lemma postage {a} (f : F.cap [y] j e ⟶d F.cap [x] k d)
    (i : d ≤ a) (inj : Function.Injective (F.capUp [x] k i).f)
    (t' : F.CapSeen y [x] k a) (c : F.CapTo [y] j e [x] k a)
    (eq : ∀ z, (F.capUp [x] k i).f (f.f z) = c.map.f z) :
    Postage p f where
  start ne b z := by
    apply inj
    rw [eq]
    exact (F.capUpTo _ _ ne).diamond c b (F.capUpTo _ _ i) z
  comm l t r := by
    refine Hom.ext ?_
    apply LinearMap.ext
    intro z
    apply inj
    simp only [Hom.comp_f,LinearMap.comp_apply]
    rw [eq,l.cap_up t t' i,eq]
    exact (l.cap_nat (F.capSeen_of_mem (List.mem_cons_self ..)) t' c r z).symm

lemma cap_id {s} {op : F.Op F k s} (hop : op.Matches (Op.id F k))
    (i : e+s ≤ d) (j : e ≤ d) (S) :
    op.capMap S i = F.capUp S k j := by
  have h := congrArg (fun z => z.capMap S (add_sub_cancel e d).le)
    (hop (le_sub_iff_add_le'.mpr i) (sub_nonneg.mpr j))
  simpa only [Op.capMap_pay,Op.capMap_id] using h

end

section

open Studio Local CMP Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal} {A : Affix S.F B} (g : A.Billed)
  (p : ℕ) [Fact p.Prime]
variable {X Y : Test} {x y : ℕ} {k j : Set (Paint K)} {d e : Paint K}
open scoped DC

variable (M : Coef) (h : Bower A X x k) (l : Growth x d)
    (h' : Bower A Y y j) (l' : Growth y e) (q : X ≤ Y)

/-- A mail carrier for ordinary caps across a plain face. -/
structure Raven where
  send : (S.F M).cap [tick K p y] j e ⟶d (S.F M).cap [tick K p x] k d
  postage : Postage p send
  plain z :
    leaf g p M h l (send.cycles 0 z) = (B.plain M q).loc _ (leaf g p M h' l' z)

lemma raven (reg : (S.F M).RadReg (tick K p y) k)
    (a : (S.F M).CoTimer (tick K p x) (tick K p y) k)
    (b : (S.F M).CoTimer (tick K p y) (tick K p x) k)
    (nd : 0 ≤ d) {w} (nw : 0 ≤ w) (he : e = tick K p y w)
    (jk : j ⊆ k) (grant : (S.F M).Grants k (d-e)) :
    Nonempty (Raven g p M h l h' l' q) := by
  let F := S.F M
  have i : d ≤ d+e := le_add_of_nonneg_right (he.symm ▸ map_nonneg _ nw)
  have m : e ≤ d+e := le_add_of_nonneg_left nd
  have s : e+(d-e) ≤ d := (add_sub_cancel ..).le
  have c := (F.capResTo [tick K p y] jk e).trans (a.capTo _)
  obtain ⟨op,hop⟩ := grant.witness
  refine ⟨⟨(op.capMap _ s).comp c.map,?_,?_⟩⟩
  · refine postage p _ i (cancel_cap reg a b nw (by rw [he]) i)
      (a.cap_seen _) (c.trans (F.capUpTo _ _ m)) ?_
    intro z
    rw [DC.Hom.comp_f,LinearMap.comp_apply,Op.capMap_post,cap_id hop _ m]
    exact c.map_trans _ z
  · intro z
    refine (plain_link g M h.cut h'.cut q).push (h'.line p l') (h.line p l)
      ((Tow.op op _ s).comp (Tow.route (g.place_to M h'.cut h.cut q e) c)) ?_ z
    have pk : Pegs K X.face e := (h'.peg l').widen q.1.1
    intro v
    change (A.plain M q).f (((A.place M Y h'.cut).emb e).f v) = ((A.place M X h.cut).emb d).f _
    rw [DC.Hom.comp_f,LinearMap.comp_apply,g.place_fits M h'.cut h.cut q (h'.peg l'),
      ← (A.place M X h.cut).up (h.peg l) ((h.peg l).add pk) i,
      Op.post_apply,hop.map _ ((add_zero _).le.trans m),Op.id_map,
      (A.place M X h.cut).up pk ((h.peg l).add pk)]

lemma y_grant (reg : (S.F M).RadReg (tick K p y) k)
    (b : (S.F M).CoTimer (tick K p y) (tick K p x) k) {w} (nw : 0 ≤ w) :
    ∃ u, 0 ≤ u ∧ (S.F M).Grants k (tick K p x u - tick K p y w) :=
  let ⟨u,nu,guard⟩ := b w nw
  ⟨u,nu,(reg.monic nw).grants guard⟩

end

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
