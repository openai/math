module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Spark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Repack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Sides

/-!
# Angular split of a packet

Modular pad, paired side actions, send carry then two shards.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter Multiset
open scoped Topology
open Thin

set_option autoImplicit false

open NumberField Ridge
open scoped RealInnerProductSpace
open Real (log)

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

namespace View

variable {w : View V} {s : Raster V L} {o : Pole} {C : Cone} {k : ℝ} {a : Apt V.N}
  {x y z : Code L}

lemma Face.add {u v} (h : w.Face s a u x) (g : w.Face s a v x) :
    w.Face s a (u+v) x := by
  intro r hr
  have hr' : 0 ≤ 2*r := by positivity
  exact (h _ hr').arc (g _ hr') (d := 1/2) ⟨by norm_num,by norm_num⟩
    (by rw [smul_add,smul_smul,smul_smul,show (1:ℝ)-1/2 = 1/2 by norm_num,
            show 1/2*(2*r) = r by ring])

lemma Face.scale {u} (h : w.Face s a u x) {t : ℝ} (ht : 0 ≤ t) :
    w.Face s a (t • u) x :=
  fun _ hr => by rw [smul_smul]; exact h _ (mul_nonneg hr ht)

lemma Typed.pair (hy : w.Face s V.ap ((Edge.mk .plus k).vec o) y)
    (hz : w.Face s V.ap ((Edge.mk .minus k).vec o) z)
    (back : w.Silent s o.rev (y ⊔ z)) (tx : w.Typed s o C x)
    (py : y ≤ x ⊔ z) (pz : z ≤ x ⊔ y) (kl : C.l ≤ k) (kh : k ≤ C.h) :
    w.Typed s o C (y ⊔ z) := by

  rintro (_|_)
  · have e : (C.edge .plus).vec o = (Edge.mk .plus k).vec o + (C.h-k) • o.rev.axis := by
      apply Complex.ext <;> simp [Cone.edge]
      ring
    have g : w.Face s V.ap ((C.edge .plus).vec o) y := by
      rw [e]; exact hy.add ((back.mono le_sup_left).scale (by linarith))
    exact g.sup (((tx .plus).sup g).mono pz)
  · have e : (C.edge .minus).vec o = (Edge.mk .minus k).vec o + (k-C.l) • o.rev.axis := by
      apply Complex.ext <;> simp [Cone.edge]
      ring
    have g : w.Face s V.ap ((C.edge .minus).vec o) z := by
      rw [e]; exact hz.add ((back.mono le_sup_right).scale (by linarith))
    exact (((tx .minus).sup g).mono py).sup g

lemma Tag.pair [Nonempty L] [SaveAPI] {P : Palette} {m} {a b : ℝ} {y z : L → 𝓞 P.F} {e : Edge}
    (hy : w.Face s V.ap (e.vec o) (info y))
    (hz : w.Face s V.ap (e.rev.vec o) (info z))
    (t : w.Tag s P o a b m (y+z)) :
    w.Tag s P o a b m y ∧ w.Tag s P o a b m z := by
  suffices u : w.Tag s P o a b m y from ⟨u,by simpa using t.sub u⟩
  apply tag_ae hy.home
  intro d
  filter_upwards [avoid (e.vec_ne o) 0] with q h hq
  rcases h.lt_or_gt with hn | hp
  · simpa using (t.deep hq d).sub (hz.deep (by rw [Edge.rev_vec, inner_neg_left]; linarith))
  exact hy.deep hp

end View


variable {n : ℕ}

omit [VerticalSystem] in
lemma log_card_bundle (n : ℕ) (X : Type) :
    log (Nat.card (Fin n → X)) = n * log (Nat.card X) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]

/-- A box cut on a zero-based signal. -/
def dieSide (g : Grid) (a : Apt V.N) (e : Edge) {N} (hn : 0 < N) {y : L → Fin n → 𝓞 g.F}
    (by' : ∀ i, g.Base (col y i) N) : Side V L where
  a := a
  edge := e
  y := info y
  cost := e.mass * (n * (g.d * log N))
  bound := by
    have := g.die_nonempty hn
    refine ⟨Fin n → g.Die N,inferInstance,inferInstance,
      fun l i => ⟨_,by' i l⟩,?_,by rw [log_card_bundle,g.die_log]⟩
    exact Setoid.ext fun _ _ => ⟨fun h => funext fun i => Subtype.ext (congrFun h i),
      fun h => funext fun i => congrArg Subtype.val (congrFun h i)⟩

variable [Nonempty L] [SaveAPI] {T : Teller V} {A : Stack V L}
  {d : Clock} {r : Leaf} {c k : ℝ}

namespace Leaf

/-- Split with given y,z data (after adding pad). -/
lemma divide (pos : 0 < n) (hn : 0 < r.N) (kl : r.C.l < k) (kh : k < r.C.h)
    {x y z : L → Fin n → 𝓞 r.P.F}
    (wx : r.Written (focus A d) x) (by' : ∀ i, r.P.Base (col y i) r.N) (bz : ∀ i, r.P.Base (col z i) r.N)
    (p : Till T A ⟨d,r.o⟩ (info y ⊔ info z) c)
    (py : info y ≤ info x ⊔ info z) (pz : info z ≤ info x ⊔ info y)
    (px : info x ≤ info y ⊔ info z)
    {v : L → Fin n → 𝓞 r.P.F} (hv : ∀ i, r.P.Base (col v i) 2) (pv : info v ≤ info y ⊔ info z) (eq : y+z = x + r.N • v) :
    let C : Cone := ⟨_,_,kl⟩
    let D : Cone := ⟨_,_,kh⟩
    ∃ Y Z, Has { r with C } T Y ∧ Has { r with C := D } T Z ∧
      energy A ⟨d,r.o⟩ (info y ⊔ info z) - n * (r.P.d * log r.N) - n * r.C.arch * (r.P.d * log 2) ≤
        n * (Y.entropy * C.arch + Z.entropy * D.arch) ∧
      n * (Y.height * C.arch + Z.height * D.arch) ≤ c := by
  intro C D
  let e : Edge := ⟨.plus,k⟩
  let sy := dieSide r.P.toGrid V.ap e hn by'
  let sz := dieSide r.P.toGrid V.ap e.rev hn bz
  obtain ⟨B,i,q,j,h,done⟩ := Side.batch (sy ::ₘ sz ::ₘ 0) (by simp [sy,sz,dieSide]) p
  simp only [map_cons,map_zero,sum_cons,sum_zero,add_zero,sy,sz,dieSide,Edge.rev_mass] at h
  have dy := done sy (by simp)
  have dz := done sz (by simp)
  have wx' : r.Written (focus B i) x := wx.keep (j.keeps.mono px)
  have ty (w) := View.Typed.pair (dy w) (dz w) (q.back w) (wx'.typed w) py pz kl.le kh.le
  have bound := q.box pv (fun i => (hv i).box) (by decide) (fun w => (ty w).mono pv)
  obtain ⟨B',t,q'⟩ := q.reveal pv

  have dy' (w) := (dy w).more (w.free t.focus)
  have dz' (w) := (dz w).more (w.free t.focus)
  have ty' (w) := (ty w).more (w.free t.focus)
  have gt (w : View V) (l) : w.Tag (focus B' i) r.P r.o r.a r.b r.m (col (y+z) l) := by
    rw [eq]; exact ((wx'.more t.focus).tag w l).add (((t.spent w).mono (col_le _ l)).tag.nsmul _)
  have tags (w) (l) := View.Tag.pair (e := e) ((dy' w).mono (col_le _ l)) ((dz' w).mono (col_le _ l)) (gt w l)
  have wy : Written { r with C } (focus B' i) y := by
    refine ⟨fun i => (by' i).box, ?_, fun w l => (tags w l).1⟩
    rintro w (_|_)
    · exact dy' w
    · exact (ty' w .minus).mono le_sup_left
  have wz : Written { r with C := D } (focus B' i) z := by
    refine ⟨fun i => (bz i).box, ?_, fun w l => (tags w l).2⟩
    rintro w (_|_)
    · exact (ty' w .plus).mono le_sup_right
    · exact dz' w
  obtain ⟨_,_,hy,ey,t2,g⟩ := q'.send pos (r := { r with C }) wy le_sup_left
  obtain ⟨_,hz,ez,bz'⟩ := g.one pos (r := { r with C := D }) (wz.more t2.focus) le_sup_right
  have endE := g.completes t2 le_sup_right le_rfl
  rw [Nat.cast_ofNat] at bound
  have step := t.split
  dsimp only at bound ey ez endE bz' step
  exact ⟨_,_,hy,hz,by linarith,by linarith⟩


lemma Has.split {X} (hx : r.Has T X) (hn : 0 < r.N) (kl : r.C.l < k) (kh : k < r.C.h)
    {ε : ℝ} (he : 0 < ε) :
    let C : Cone := ⟨_,_,kl⟩
    let D : Cone := ⟨_,_,kh⟩
    ∃ Y Z, Has { r with C } T Y ∧ Has { r with C := D } T Z ∧
      (X.entropy - r.P.d * log 2) * r.C.arch ≤
        Y.entropy * C.arch + Z.entropy * D.arch ∧
      Y.height * C.arch + Z.height * D.arch ≤ X.height * r.C.arch + ε := by
  obtain ⟨n,pos,L,_,_,A,d,x₀,w,p,e⟩ := hx.open_till he
  obtain ⟨x₁,e₁,bx,w⟩ := w.normalize
  rw [← e₁] at p e
  let M := Fin n → r.P.Die r.N
  have := r.P.die_nonempty hn
  let x : L × M → _ := x₁ ∘ Prod.fst
  let y : L × M → _ := fun l i => Subtype.val (l.2 i)
  have by' : ∀ i, r.P.Base (col y i) r.N := fun i => (r.P.die_base _).comp (fun l : L × M => l.2 i)
  choose z₀ v₀ bz f g hv h s using fun i => ((bx i).comp Prod.fst).split (by' i) hn
  let z := col z₀
  let v := col v₀
  let rem (u : Fin n → _) := fun i => r.P.rem r.N (u i)
  let quo (u : Fin n → _) := fun i => r.P.quo r.N (u i)
  have ez : z = rem ∘ (x - y) := funext fun l => funext fun i => congrFun (f i) l
  have ey : y = rem ∘ (x - z) := funext fun l => funext fun i => congrFun (g i) l
  have ev : v = quo ∘ (y + z) := funext fun l => funext fun i => congrFun (h i) l
  have eq : y + z = x + r.N • v := funext fun l => funext fun i => congrFun (s i) l
  have pz : info z ≤ info x ⊔ info y := by
    conv_lhs => rw [ez]
    exact (info_map_le ..).trans (info_sub_le ..)
  have py : info y ≤ info x ⊔ info z := by
    conv_lhs => rw [ey]
    exact (info_map_le ..).trans (info_sub_le ..)
  have pv : info v ≤ info y ⊔ info z := by
    rw [ev]; exact (info_map_le ..).trans (info_add_le ..)

  have px : info x ≤ info y ⊔ info z := by
    rw [← show y+z - r.N • v = x by rw [eq,add_sub_cancel_right]]
    refine (info_sub_le ..).trans (sup_le (info_add_le ..) ?_)
    exact (info_map_le v (r.N • ·)).trans pv
  have sx : expanded (info x₁) M = info y ⊔ info z := by
    have k : info (Prod.snd : L × M → M) = info y :=
      Setoid.ext fun _ _ => ⟨fun k => funext fun i => congrArg Subtype.val (congrFun k i),
        fun k => funext fun i => Subtype.ext (congrFun k i)⟩
    rw [expanded,k]
    exact le_antisymm (sup_le px le_sup_left) (sup_le le_sup_right pz)
  obtain ⟨B,q,f,e',_⟩ := p.expand M
  rw [sx] at q e'
  rw [e, show log (Nat.card M) = _ from log_card_bundle _ _, r.P.die_log] at e'
  obtain ⟨Y,Z,hy,hz,l,h⟩ := divide (z := z) pos hn kl kh (w.keep (Keeps.along (f.2 d)))
    by' bz q py pz px hv pv eq
  rw [e'] at l
  dsimp only
  exact ⟨Y,Z,hy,hz,le_of_mul_le_mul_left (by linarith) (show 0 < (n:ℝ) by positivity),
    le_of_mul_le_mul_left h (by positivity)⟩

end Leaf

lemma Teller.split {P : Palette} {o : Pole} {l h m a b N} (v : Valid l h m a b N)
    {X} (hx : T.pack P o l h m a b N X) (kl : l < k) (kh : k < h)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Y Z, T.pack P o l k m a b N Y ∧ T.pack P o k h m a b N Z ∧
      (X.entropy - P.d * log 2) * aperture l h ≤
        Y.entropy * aperture l k + Z.entropy * aperture k h ∧
      Y.height * aperture l k + Z.height * aperture k h ≤ X.height * aperture l h + ε := by
  obtain ⟨_,_,hy,hz,g⟩ := (hx v.sector).split v.side kl kh he
  exact ⟨_,_,fun _ => hy,fun _ => hz,g⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
