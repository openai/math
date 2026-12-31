module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Trip
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SameFace

/-!
# Decoding deck-invariant families

Under separation and coverage axioms for tiny fans,
the native face module is a retract. Same-face gluing.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Lens

open Function Finset DC
open scoped Classical

variable {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} (L : Lens J C G)
  {s t r : Finset ℕ} {u v : Tape C} {D E : ShortFan h}

/-- Can test and lift components by probes at tiny fans. -/
structure Clear (δ : ℝ) : Prop where
  pos : 0 < δ
  bound : δ ≤ h
  ext {D : ShortFan h} (k : InPlay J D) {x y} : (∀ a, L.proj a D x = L.proj a D y) → x = y
  few {D : ShortFan h} (k : InPlay J D) : (Set.range (fun a => L.proj a D)).Finite
  ortho {D : ShortFan h} (k : InPlay J D) {a b} (m : ¬ Match D.val.face a b) (x) :
    L.proj a D (L.proj b D x) = 0
  lift {D : ShortFan h} (k : InPlay J D) (tiny : D.val.Short δ)
    {a} (live : L.proj a D ≠ 0) : ∃ u, baseColor u = a ∧ L.Probe u D
  uniq {D : ShortFan h} (k : InPlay J D) (tiny : D.val.Short δ)
    {u v : Tape C} (p : L.Probe u D) (q : L.Probe v D) (live : L.e u D ≠ 0)
    (m : Match D.val.face (baseColor u) (baseColor v)) :
    ∃ n, Match D.val.face (wind n u) v
  up {D E : ShortFan h} (k : InPlay J D) (tiny : D.val.Short δ) (tiny' : E.val.Short δ)
    {u : Tape C} (p : L.Probe u D) (live : L.e u D ≠ 0) (a : D ≤ E) :
    L.Probe u E

namespace Clear

variable {L} {δ : ℝ} (Q : L.Clear δ)

include Q

theorem detect (k : InPlay J D) (t : D.val.Short δ) {x y}
    (g : ∀ u, L.Probe u D → L.e u D ≠ 0 → L.e u D x = L.e u D y) :
    x = y := by
  apply Q.ext k
  intro a
  by_cases n : L.proj a D = 0
  · simp [n]
  obtain ⟨u,rfl,p⟩ := Q.lift k t n
  exact g u p n

theorem pack_ex (k : InPlay J D) (t : D.val.Short δ) (s x) :
    ∃ y, ∀ u, L.Probe u D → L.e u D y = L.trip u D s (L.incl.f x) := by
  let F := {f | ∃ u, L.Probe u D ∧ L.e u D = f}
  have fin : F.Finite := (Q.few k).subset (by rintro _ ⟨u,_,rfl⟩; exact ⟨_,rfl⟩)
  let := fin.fintype
  choose v p e using (fun i : F => i.prop)
  let z (i) := L.trip (v i) D s (L.incl.f x)
  refine ⟨∑ i, z i, fun u q => ?_⟩
  by_cases n : L.e u D = 0
  · rw [← L.trip_fixed,n]; rfl
  let j : F := ⟨L.e u D,⟨u,q,rfl⟩⟩
  have ej : L.e (v j) D = L.e u D := e j
  have fixed (i) : L.e (v i) D (z i) = z i := L.trip_fixed ..
  rw [map_sum,sum_eq_single j]
  · rw [← ej, fixed]
    have m : Match D.val.face (baseColor u) (baseColor (v j)) := by
      by_contra h
      apply n
      ext a
      have b : L.e u D (L.e (v j) D a) = 0 := Q.ortho k h a
      rwa [ej,L.idemp k] at b
    obtain ⟨n,m⟩ := Q.uniq k t q (p j) n m
    unfold z; rw [← L.trip_match m,L.trip_invariant]
  · intro i _ ne
    rw [← fixed i]
    exact Q.ortho k (fun m => ne (Subtype.ext ((e i).symm.trans (L.proj_congr k m.symm)))) _
  · simp

def pack (k : InPlay J D) (t : D.val.Short δ) (s : Finset ℕ) :
    L.fixedStage.whole →ₗ[R] G.val D where
  toFun x := (Q.pack_ex k t s x).choose
  map_add' x y := Q.detect k t (fun u p _ => by
    have e z := (Q.pack_ex k t s z).choose_spec u p
    rw [e (x+y)]
    simp only [map_add,e])
  map_smul' c x := Q.detect k t (fun u p _ => by
    have e z := (Q.pack_ex k t s z).choose_spec u p
    rw [e (c • x)]
    simp only [RingHom.id_apply,map_smul,e])

theorem open_pack (k : InPlay J D) (t : D.val.Short δ) (p : L.Probe u D) (s x) :
    L.e u D (Q.pack k t s x) = L.trip u D s (L.incl.f x) :=
  (Q.pack_ex k t s x).choose_spec _ p

theorem res (k : InPlay J D) (t : D.val.Short δ) (t' : E.val.Short δ) (a : D ≤ E)
    (b : s ⊆ E.val.face) (x) :
    G.res a (Q.pack (k.up a) t' s x) = Q.pack k t s x :=
  Q.detect k t (fun u p n => by
    have q := Q.up k t t' p n a
    rw [Q.open_pack k t p,← L.trip_res k p q a b,← Q.open_pack (k.up a) t' q]
    exact (L.factor _ k a _).symm)

theorem pack_p (k : InPlay J D) (t : D.val.Short δ) (s d x) :
    Q.pack k t s (L.fixedStage.whole.p d x) = if d = #s then Q.pack k t s x else 0 :=
  Q.detect k t (fun u p _ => by
    rw [Q.open_pack k t p,← L.incl.p_f,L.trip_p]
    split; rw [Q.open_pack k t p]; rw [map_zero])

theorem pack_d (k : InPlay J D) (t : D.val.Short δ) (l : Face J s)
    (a : s ⊆ D.val.face) (x) :
    Q.pack k t s (L.fixedStage.whole.d x) =
      ∑ i ∈ s, Cell.sign s i • Q.pack k t (s.erase i) x :=
  Q.detect k t (fun u p _ => by
    rw [Q.open_pack k t p,← L.incl.d_f,L.trip_d k l a,map_sum]
    exact sum_congr rfl (fun _ _ => by rw [map_zsmul,Q.open_pack k t p]))

theorem pack_bad (k : InPlay J D) (t : D.val.Short δ) (l : ¬ Face J s) (x) :
    Q.pack k t s x = 0 :=
  Q.detect k t (fun u p _ => by rw [Q.open_pack k t p,L.trip_bad l,map_zero]; rfl)

theorem pack_encode (k : InPlay J D) (t : D.val.Short δ)
    (a : s ⊆ D.val.face) (x) :
    Q.pack k t s (L.encode.f x) = G.read J D s x :=
  Q.detect k t (fun u p _ => by rw [Q.open_pack k t p,L.trip_encode k p a])

end Clear
end Lens

open Function Finset DC
open scoped Classical

abbrev wide {h r : ℝ} (a : h ≤ r) (D : ShortFan h) : ShortFan r :=
  ⟨D.val,D.prop.mono a⟩

theorem wider {h r : ℝ} (a : h ≤ r) {D E : ShortFan h} (p : D ≤ E) :
    wide a D ≤ wide a E := p

/-- Additive splitting on raw fans up to the working horizon. -/
structure Relay {S : Type} [Ring S] {r : ℝ} (N : Germ S r)
    {R : Type} [Ring R] {h : ℝ} (G : Germ R h) where
  le : h ≤ r
  up (D) : N.val (wide le D) →+ G.val D
  back (D) : G.val D →+ N.val (wide le D)
  left (D x) : back D (up D x) = x
  up_res {D E} (a : D ≤ E) (x) :
    up D (N.res (wider le a) x) = G.res a (up E x)
  back_res {D E} (a : D ≤ E) (x) :
    back D (G.res a x) = N.res (wider le a) (back E x)

namespace Relay

variable {S : Type} [Ring S] {r : ℝ} {N : Germ S r}
  {R : Type} [Ring R] {J : Finset ℕ} {h : ℝ} {G : Germ R h} (T : Relay N G)

def rise (x : Block N J) : Block G J :=
  G.record J (fun D s => T.up D (N.read J _ s x)) (by
    intro D E a s l b
    rw [← T.up_res, N.res_read (wider T.le a) l b])

theorem read_rise (D : ShortFan h) (s) (x : Block N J) :
    G.read J D s (T.rise x) = T.up D (N.read J (wide T.le D) s x) := by
  by_cases l : Live J s ∧ s ⊆ D.val.face
  · exact G.read_record D l.1 l.2 _ _
  rw [G.read_bad D l,N.read_bad (wide T.le D) l,LinearMap.zero_apply,
    LinearMap.zero_apply,map_zero]

theorem rise_zero : T.rise (0 : Block N J) = 0 :=
  G.read_ext (fun _ _ _ _ => by rw [T.read_rise,map_zero,map_zero,map_zero])

theorem rise_p (x : Block N J) (d) :
    (Block G J).p d (T.rise x) = T.rise ((Block N J).p d x) :=
  G.read_ext (fun _ _ _ _ => by
    rw [G.read_p,T.read_rise,T.read_rise,N.read_p]
    split; rfl; rw [map_zero])

theorem rise_d (x : Block N J) :
    (Block G J).d (T.rise x) = T.rise ((Block N J).d x) :=
  G.read_ext (fun _ l D b => by
    rw [G.read_d D l b,T.read_rise,N.read_d _ l b,map_sum]
    exact sum_congr rfl (fun _ _ => by rw [map_zsmul,T.read_rise]))

end Relay

namespace Lens

structure Decoder {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} (L : Lens J C G)
    {S : Type} [Ring S] {r : ℝ} (N : Germ S r) where
  link : Relay N G
  glue : N.Local
  δ : ℝ
  clear : L.Clear δ

namespace Decoder

variable {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} {L : Lens J C G}
  {S : Type} [Ring S] {r : ℝ} {N : Germ S r}
  [SysAPI] (B : Decoder L N)
  {s : Finset ℕ} {D : ShortFan h}

theorem ext {x y : Block N J} {c : ℝ} (pos : 0 < c) (w : c ≤ h)
    (g : ∀ D : ShortFan h, InPlay J D → D.val.Short c →
      N.read J (wide B.link.le D) D.val.face x = N.read J (wide B.link.le D) D.val.face y) :
    x = y := by
  funext s hs
  have l : Live J s := hs.down
  refine B.glue.face_ext pos (w.trans B.link.le) (live_iff.mp l).ne _ _ ?_
  intro D d t; subst s
  have e : N.read J D D.val.face x = N.read J D D.val.face y :=
    g ⟨D.val,t.mono w⟩ (live_iff.mp l).sub t
  rwa [N.read_good D l le_rfl,N.read_good D l le_rfl] at e

theorem decoded (x : L.fixedStage.whole) :
    ∃ y : Block N J, ∀ D k t,
      N.read J (wide B.link.le D) D.val.face y =
        B.link.back D (B.clear.pack k t D.val.face x) := by
  have ex (s : Finset ℕ) (l : Face J s) :
      ∃ z : N.extend.val (.full s), ∀ (D : ShortFan h) k t (d : D.val.face = s),
        N.evalShort (wide B.link.le D) (Fan.area_le_full.mpr d.ge) z =
          B.link.back D (B.clear.pack k t s x) := by
    let cut (D : ShortFan r) (t : D.val.Short B.δ) : ShortFan h :=
      ⟨D.val,t.mono B.clear.bound⟩
    let f (D : ShortFan r) (d : D.val.face = s) (t) : N.val D :=
      B.link.back (cut D t) (B.clear.pack (D := cut D t) (d.le.trans l.sub) t s x)
    obtain ⟨z,hz⟩ := B.glue.face_glue B.clear.pos (B.clear.bound.trans B.link.le) l.ne f (by
      intro D E a d e t u
      have b : cut D t ≤ cut E u := a
      unfold f
      have k : InPlay J (cut D t) := d.le.trans l.sub
      exact (B.link.back_res b _).symm.trans
        (congrArg _ (B.clear.res k t u b e.ge x)))
    exact ⟨z,fun D _ t d => hz _ d t⟩
  choose z hz using ex
  refine ⟨fun s l => z s (live_iff.mp l.down), fun D k t => ?_⟩
  rw [N.read_good _ (InPlay.face k).live (show D.val.face ⊆ D.val.face from le_rfl)]
  exact hz _ _ D k t rfl

def down : L.fixedStage.whole →+ Block N J where
  toFun x := (B.decoded x).choose
  map_zero' := B.ext B.clear.pos B.clear.bound (fun D k t => by
    rw [(B.decoded 0).choose_spec D k t,map_zero,map_zero,map_zero])
  map_add' x y := B.ext B.clear.pos B.clear.bound (fun D k t => by
    rw [(B.decoded (x+y)).choose_spec D k t, map_add,map_add,map_add,
      (B.decoded x).choose_spec D k t,(B.decoded y).choose_spec D k t])

theorem read_down_full (k : InPlay J D) (t : D.val.Short B.δ) (x) :
    N.read J (wide B.link.le D) D.val.face (B.down x) =
      B.link.back D (B.clear.pack k t D.val.face x) :=
  (B.decoded x).choose_spec D k t

omit [SysAPI] in
theorem slim : B.δ / 10 ≤ B.δ := by linarith [B.clear.pos]

theorem read_down (k : InPlay J D) (t : D.val.Short (B.δ / 10))
    (a : s ⊆ D.val.face) (x) :
    N.read J (wide B.link.le D) s (B.down x) =
      B.link.back D (B.clear.pack k (t.mono B.slim) s x) := by
  by_cases l : Face J s
  · obtain ⟨F,e,u,b⟩ := t.project B.clear.pos l.ne D.val a
    subst s
    let E : ShortFan h := ⟨F,u.mono B.clear.bound⟩
    have b : D ≤ E := b
    rw [← N.res_read (wider B.link.le b) l.live (show F.face ⊆ F.face from le_rfl),
      B.read_down_full (k.up b) u,← B.link.back_res b,B.clear.res k (t.mono B.slim) u b le_rfl]
  · rw [N.read_bad _ (fun g => l (live_iff.mp g.1)),B.clear.pack_bad k _ l,map_zero]
    rfl

theorem down_d (x) :
    (Block N J).d (B.down x) = B.down (L.fixedStage.whole.d x) :=
  B.ext (div_pos B.clear.pos (by norm_num)) (B.slim.trans B.clear.bound) (fun D k t => by
    have a : D.val.face ⊆ D.val.face := le_rfl
    rw [N.read_d _ k.face.live a,B.read_down k t a,B.clear.pack_d k _ k.face a,map_sum]
    exact sum_congr rfl (fun i _ => by rw [map_zsmul,B.read_down k t (erase_subset i _)]))

theorem down_p (d x) :
    (Block N J).p d (B.down x) = B.down (L.fixedStage.whole.p d x) :=
  B.ext B.clear.pos B.clear.bound (fun _ k t => by
    rw [N.read_p,B.read_down_full k t,B.read_down_full k t,B.clear.pack_p]
    split; rfl; rw [map_zero])

theorem down_encode {x : Block G J} {y : Block N J}
    (g : ∀ D : ShortFan h, InPlay J D →
      B.link.back D (G.read J D D.val.face x) =
        N.read J (wide B.link.le D) D.val.face y) :
    B.down (L.encode.f x) = y :=
  B.ext B.clear.pos B.clear.bound (fun D k t => by
    rw [B.read_down_full k t,B.clear.pack_encode k t le_rfl,g D k])

theorem down_rise (x : Block N J) :
    B.down (L.encode.f (B.link.rise x)) = x :=
  B.down_encode (fun _ _ => by rw [B.link.read_rise,B.link.left])

omit [SysAPI] in
private theorem cls_eq (X : DC R) (d) {x y}
    (px : X.p d x = x) (dx : X.d x = 0)
    (py : X.p d y = y) (dy : X.d y = 0) :
    X.cls d x = X.cls d y ↔ ∃ z, X.d z = x - y := by
  rw [← sub_eq_zero,← X.cls_sub d dx dy,X.cls_eq_zero]
  · rw [map_sub,px,py]
  · rw [map_sub,dx,dy,sub_self]

theorem represent (d) (c : (Block N J).H d) :
    ∃ a : L.fixedStage.whole.H d,
      ∀ x, L.fixedStage.whole.p d x = x → L.fixedStage.whole.d x = 0 →
        L.fixedStage.whole.cls d x = a → (Block N J).cls d (B.down x) = c := by
  obtain ⟨y,py,dy,rfl⟩ := (Block N J).exists_cls c
  let z := L.encode.f (B.link.rise y)
  have pz : L.fixedStage.whole.p d z = z := by
    unfold z; rw [L.encode.p_f,B.link.rise_p,py]
  have dz : L.fixedStage.whole.d z = 0 := by
    unfold z; rw [L.encode.d_f,B.link.rise_d,dy,B.link.rise_zero,map_zero]
  refine ⟨L.fixedStage.whole.cls d z,fun x px dx e => ?_⟩
  obtain ⟨w,dw⟩ := (cls_eq _ _ px dx pz dz).mp e
  apply (cls_eq _ _ (by rw [B.down_p,px]) (by rw [B.down_d,dx,map_zero]) py dy).mpr
  exact ⟨B.down w,by rw [B.down_d,dw,map_sub,B.down_rise]⟩

end Decoder

variable {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} (L : Lens J C G)

theorem boundary_surj (d e : ℤ) (q : d+1=e) (h : L.stage.whole.Van e) :
    Surjective (L.short.δ d e q) :=
  fun _ => (L.short.exact_δ_H d e q _).mp (h.elim ..)

variable {L}

theorem Decoder.van {S : Type} [Ring S] {r : ℝ} {N : Germ S r}
    [SysAPI] (B : Decoder L N)
    {W : Ob R} (profile : Easel.Profile W L.stage.whole #J)
    (d : ℤ) (lo : 4 ≤ d) (hi : d+1 < #J) :
    (Block N J).Van d := by
  have zero (c : (Block N J).H d) : 0 = c := by
    obtain ⟨a,g⟩ := B.represent d c
    obtain ⟨b,rfl⟩ := L.boundary_surj (d-1) d (by omega) (profile.van d (by omega) hi) a
    rw [(profile.van (d-1) (by omega) (by omega)).elim b 0,map_zero] at g
    simpa using g 0 (map_zero _) (map_zero _) (cls_zero ..)
  exact ⟨fun a b => (zero a).symm.trans (zero b)⟩

end Lens
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
